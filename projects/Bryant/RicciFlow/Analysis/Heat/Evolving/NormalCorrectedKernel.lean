/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalResidualResolventSpatial
import RicciFlow.Analysis.Heat.Evolving.NormalResidualVolterra
import RicciFlow.Analysis.Heat.Evolving.NormalHeatPotentialPointwise
import RicciFlow.Analysis.Heat.Evolving.NormalParametrixClassical
import RicciFlow.Geometry.Operator.ScalarGeneratorAdd

/-!
# The first actual classical corrected kernel

The original finite parametrix plus the genuine time potential of its constructed
resolvent has actual finite spatial regularity and solves the canonical heat
PDE at positive gaps. The terminal time law is a genuine derivative within the
closed slab. No value at equal times is asserted to represent a kernel density.
Delta convergence, positivity and independence of choices are separate claims.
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

/-- The original parametrix plus the actual correction potential, intended
as a scalar kernel density only at strictly positive time gaps. -/
def NormalParametrixAtlas.correctedKernel
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (q₀ : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    (Q : ℝ → M → ℝ) {J₀ J : Set ℝ} (d : NormalParametrixAtlas b g Q J₀ J)
    (N : ℕ) (a z s : ℝ) (p : ℝ × (M × M)) : ℝ :=
  normalParametrix g d.coefficients d.domain d.radius N s p +
    d.heatPotential b g Q N s p.1 (fun r v =>
      normalResidualResolvent q₀ g Q d.coefficients d.domain d.radius N a z (r, v) (s, p.2.1)) p.2.2

/-- The actual corrected kernel has finite spatial regularity and the genuine
canonical heat derivative on every positive gap in the original closed slab.
At its terminal endpoint the derivative is explicitly taken within that slab. -/
theorem NormalParametrixAtlas.correctedKernel_classical
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (q₀ : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b g Q J₀ J) {m N : ℕ}
    (hN : ((m + 2 : ℕ) : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2)
    {a z : ℝ} (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀)
    {s : ℝ} (hs : s ∈ Icc a z) (hsz : s < z) (y : M) :
    (∀ t ∈ Ioc s z, ContMDiff I 𝓘(ℝ, ℝ) (m + 2 : ℕ)
      (fun x => d.correctedKernel b q₀ g Q N a z s (t, y, x))) ∧
    ∀ t ∈ Ioc s z, ∀ x : M,
      HasDerivWithinAt (fun r => d.correctedKernel b q₀ g Q N a z s (r, y, x))
        (laplacianSubPotential (g t) (Q t)
          (fun v => d.correctedKernel b q₀ g Q N a z s (t, y, v)) x) (Icc s z) t := by
  have hN₀ : (0 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2 :=
    lt_of_le_of_lt (Nat.cast_nonneg (m + 2)) hN
  have hN1 : 1 ≤ N := by
    have hp : (0 : ℝ) < (N : ℝ) := hN₀.trans_le (sub_le_self _ (by positivity))
    have : 0 < N := by exact_mod_cast hp
    omega
  have hsub : Icc s z ⊆ Icc a z := Icc_subset_Icc hs.1 le_rfl
  obtain ⟨hF, hcF⟩ := d.residualResolvent_spatial_observations
    b q₀ g hJ₀ hJ hg Q hQ hN hKJ hJJ₀
  let f : ℝ → M → ℝ := fun r v =>
    normalResidualResolvent q₀ g Q d.coefficients d.domain d.radius N a z (r, v) (s, y)
  have hf : ∀ r ∈ Icc s z, ContMDiff I 𝓘(ℝ, ℝ) (m + 2 : ℕ) (f r) :=
    fun r hr => hF (⟨r, hsub hr⟩, (⟨s, hs⟩, y))
  have hc : Continuous (fun r : Icc s z => finiteChartJetObservation d.cores (m + 2)
      (f r.val) (hf r.val r.property)) :=
    hcF.comp ((continuous_subtype_val.subtype_mk (fun r : Icc s z => hsub r.property)).prodMk
      (continuous_const (y := ((⟨s, hs⟩ : Icc a z), y))))
  obtain ⟨hV, hdV⟩ := d.heatPotential_pointwise_duhamel b g hJ₀ hg Q hQ hJ hJJ₀
    N m hN1 hsz (hsub.trans hKJ) f hf hc
  have hP (t : ℝ) (ht : t ∈ Ioc s z) :=
    d.parametrix_pointwise_generator b g Q N s y hJ (hKJ (hsub ⟨ht.1.le, ht.2⟩)) ht.1
  refine ⟨?_, ?_⟩
  · intro t ht
    exact ((hP t ht).1.of_le (by simp)).add (hV t ⟨ht.1.le, ht.2⟩)
  · intro t ht x
    have hst : t ∈ Icc s z := ⟨ht.1.le, ht.2⟩
    have hd := ((hP t ht).2 x).hasDerivWithinAt.add (hdV t hst x)
    have hcan := d.residualResolvent_volterra b q₀ g hJ₀ hJ hg Q hQ hN₀ hKJ hJJ₀
      hs (hsub hst) ht.1.le y x
    have hgen := congrFun (laplacianSubPotential_add (g t) (Q t)
      ((hP t ht).1.of_le (by simp)) ((hV t hst).of_le (by simp))) x
    apply hd.congr_deriv
    change (laplacianSubPotential (g t) (Q t)
        (fun v => normalParametrix g d.coefficients d.domain d.radius N s (t, y, v)) x +
      normalResidualKernel g Q d.coefficients d.domain d.radius N (t, x) (s, y)) +
      (f t x + laplacianSubPotential (g t) (Q t) (d.heatPotential b g Q N s t f) x +
        d.residualPotential b g Q N s t f x) =
      laplacianSubPotential (g t) (Q t)
        ((fun v => normalParametrix g d.coefficients d.domain d.radius N s (t, y, v)) +
          d.heatPotential b g Q N s t f) x
    rw [hgen]
    change normalResidualKernel g Q d.coefficients d.domain d.radius N (t, x) (s, y) +
      f t x + d.residualPotential b g Q N s t f x = 0 at hcan
    simp only [Pi.add_apply]
    linarith

/-- On the strict interior positive-gap domain the original corrected kernel
has the ordinary canonical PDE, with the original fixed-pole time derivative. -/
theorem NormalParametrixAtlas.correctedKernel_heatEquation
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (q₀ : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b g Q J₀ J) {m N : ℕ}
    (hN : ((m + 2 : ℕ) : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2)
    {a z : ℝ} (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀)
    {s t : ℝ} (hs : s ∈ Icc a z) (hst : s < t) (htz : t < z) (y x : M) :
    coefficientHeatOperator g Q (d.correctedKernel b q₀ g Q N a z s) (t, y, x) = 0 := by
  have hd := (d.correctedKernel_classical b q₀ g hJ₀ hJ hg Q hQ hN hKJ hJJ₀
    hs (hst.trans htz) y).2 t ⟨hst, htz.le⟩ x
  have he := (hd.hasDerivAt (Icc_mem_nhds hst htz)).deriv
  dsimp only [coefficientHeatOperator]
  rw [he]
  dsimp only [laplacianSubPotential]
  ring

end HeatParametrix
