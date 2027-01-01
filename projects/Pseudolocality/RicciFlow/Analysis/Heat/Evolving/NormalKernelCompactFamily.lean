/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalSmoothDataInitial
import RicciFlow.Analysis.Heat.Evolving.NormalGeneratorContinuity
import RicciFlow.Analysis.Heat.Evolving.NormalKernelSpatialSmooth
import RicciFlow.Geometry.Operator.PotentialCompactFamilyBootstrap
import RicciFlow.Analysis.Heat.Evolving.NormalKernelJointObservations

/-!
# The actual corrected kernel as a smooth compact family

At a fixed earlier time the entire earlier pole is retained in the actual
supremum-norm continuous-map space. The original corrected kernel, not a
replacement density, is jointly smooth into this space on every closed
positive-gap later slab.
-/
set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal
open RicciFlow.Geometry.Operator
open ChartedSpace MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

variable [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g

private local instance {ι : Type*} [Fintype ι]
    (K : ι → CompactPreferredChartCore I M) (m : ℕ) :
    NormedAddCommGroup (FiniteChartJetSpace K m) := by
  dsimp only [FiniteChartJetSpace]
  infer_instance
private local instance {ι : Type*} [Fintype ι]
    (K : ι → CompactPreferredChartCore I M) (m : ℕ) :
    NormedSpace ℝ (FiniteChartJetSpace K m) := by
  dsimp only [FiniteChartJetSpace]
  infer_instance

/-- One original corrected kernel is jointly smooth in later spacetime
with values in the actual supremum-norm space over its entire earlier pole. -/
theorem NormalParametrixAtlas.correctedKernel_compact_family_smooth
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (q₀ : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b g Q J₀ J) {N : ℕ}
    (hN : (2 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2)
    {a z : ℝ} (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀)
    {s r : ℝ} (hs : s ∈ Icc a z) (hsr : s < r) (hrz : r < z) :
    ∃ U : ℝ → M → C(M, ℝ),
      (∀ t ∈ Icc r z, ∀ x y, U t x y =
        d.correctedKernel b q₀ g Q N a z s (t, y, x)) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, C(M, ℝ)) ∞
        (Function.uncurry U) (Icc r z ×ˢ univ) := by
  classical
  let K := fun t x y => d.correctedKernel b q₀ g Q N a z s (t, y, x)
  have hj := d.correctedKernel_continuous_joint b q₀ g hJ₀ hJ hg Q hQ
    (show (0 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2 by linarith) hKJ hJJ₀
  have hKy (t : ℝ) (ht : t ∈ Icc r z) (x : M) : Continuous (K t x) :=
    hj.comp_continuous (f := fun y => ((t, x), (s, y)))
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))
      (fun _ => ⟨hs.1, hsr.trans_le ht.1, ht.2⟩)
  let U : ℝ → M → C(M, ℝ) := fun t x => if ht : t ∈ Icc r z then ⟨K t x, hKy t ht x⟩ else 0
  have he (t : ℝ) (ht : t ∈ Icc r z) (x y : M) : U t x y = K t x y := by
    dsimp only [U]
    rw [dite_eq_left ht]
    rfl
  have hsm (t : ℝ) (ht : t ∈ Icc r z) (y : M) :
      ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => U t x y) := by
    have hh := d.correctedKernel_contMDiff_space b q₀ g hJ₀ hJ hg Q hQ hN hKJ hJJ₀ hs
      ⟨hs.1.trans (hsr.trans_le ht.1).le, ht.2⟩ (hsr.trans_le ht.1) y
    exact hh.congr (fun x => he t ht x y)
  have hc (m : ℕ) : Continuous (fun w : Icc r z × M => finiteChartJetObservation d.cores m
      (fun x => U w.1.val x w.2) ((hsm w.1.val w.1.property w.2).of_le (by simp))) := by
    obtain ⟨hK, hcK⟩ := d.correctedKernel_joint_spatial_observations_all_orders
      b q₀ g hJ₀ hJ hg Q hQ (m := m) hN hKJ hJJ₀
    let Z := {w : Icc a z × (Icc a z × M) | w.2.1.val < w.1.val}
    let k : Icc r z × M → Z := fun w =>
      ⟨(⟨w.1.val, hs.1.trans (hsr.trans_le w.1.property.1).le, w.1.property.2⟩,
        (⟨s, hs⟩, w.2)), hsr.trans_le w.1.property.1⟩
    have hk : Continuous k :=
      (((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk
        (continuous_const.prodMk continuous_snd)).subtype_mk _
    apply (hcK.comp (f := k) hk).congr
    intro w
    exact finiteChartJetObservation_congr d.cores m (hK (k w))
      ((hsm w.1.val w.1.property w.2).of_le (by simp))
      (funext (fun x => (he w.1.val w.1.property x w.2).symm))
  have hd (t : ℝ) (ht : t ∈ Ioo r z) (x y : M) : HasDerivAt (fun v => U v x y)
      (laplacianSubPotential (g t) (Q t) (fun v => U t v y) x) t := by
    have hh := (d.correctedKernel_classical b q₀ g hJ₀ hJ hg Q hQ (m := 0) hN
      hKJ hJJ₀ hs (hsr.trans hrz) y).2 t ⟨hsr.trans ht.1, ht.2.le⟩ x
    have hh' := hh.hasDerivAt (Icc_mem_nhds (hsr.trans ht.1) ht.2)
    have heq : (fun v => U t v y) = (fun v => K t v y) :=
      funext (fun v => he t (Ioo_subset_Icc_self ht) v y)
    rw [heq]
    apply hh'.congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with v hv
    exact he v hv x y
  refine ⟨U, he, ?_⟩
  exact contMDiffOn_compact_family_of_potential_equation g Q hJ₀ hg hQ hrz
    ((Icc_subset_Icc (hs.1.trans hsr.le) le_rfl).trans (hKJ.trans hJJ₀))
    d.cores d.cover U hsm hc hd

end HeatParametrix
