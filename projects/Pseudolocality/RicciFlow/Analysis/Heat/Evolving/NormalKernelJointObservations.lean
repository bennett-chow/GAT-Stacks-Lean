/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelContract
import RicciFlow.Analysis.Heat.Evolving.NormalCorrectedKernel
import RicciFlow.Analysis.Heat.Evolving.NormalHeatPotentialJointParameter
import RicciFlow.Analysis.Heat.Evolving.NormalKernelSpatialSmooth
import RicciFlow.Analysis.Manifold.ChartJetManifoldParameter
import RicciFlow.Analysis.Manifold.ChartJetJointContinuity

/-!
# Actual spatial observations jointly in both times and the earlier pole

The actual corrected kernel represents the constructed continuous-data
solution at every positive time gap. The original earlier slice volume and
original Volterra correction are retained throughout the actual integrals.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal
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

/-- The actual corrected kernel has continuous actual spatial observations
jointly in both original times and its earlier spatial pole. The original
positive-gap domain includes both outer endpoints. -/
theorem NormalParametrixAtlas.correctedKernel_joint_spatial_observations
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (q₀ : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b g Q J₀ J) {m N : ℕ}
    (hN : (m : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2)
    {a z : ℝ} (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀)
    : ∃ hK : ∀ w : {w : Icc a z × (Icc a z × M) | w.2.1.val < w.1.val},
        ContMDiff I 𝓘(ℝ, ℝ) m
          (fun x => d.correctedKernel b q₀ g Q N a z w.val.2.1.val
            (w.val.1.val, w.val.2.2, x)),
      Continuous (fun w : {w : Icc a z × (Icc a z × M) | w.2.1.val < w.1.val} =>
        finiteChartJetObservation d.cores m
          (fun x => d.correctedKernel b q₀ g Q N a z w.val.2.1.val
            (w.val.1.val, w.val.2.2, x)) (hK w)) := by
  let Z := {w : Icc a z × (Icc a z × M) | w.2.1.val < w.1.val}
  let f : ℝ → Z → M → ℝ := fun r w x =>
    normalResidualResolvent q₀ g Q d.coefficients d.domain d.radius N a z
      (r, x) (w.val.2.1.val, w.val.2.2)
  obtain ⟨hF, hcF⟩ := d.residualResolvent_spatial_observations b q₀ g hJ₀ hJ hg Q hQ
    hN hKJ hJJ₀
  have hf : ∀ r ∈ Icc a z, ∀ w : Z, ContMDiff I 𝓘(ℝ, ℝ) m (f r w) :=
    fun r hr w => hF (⟨r, hr⟩, w.val.2)
  have hc : Continuous (fun w : Icc a z × Z => finiteChartJetObservation d.cores m
      (f w.1.val w.2) (hf w.1.val w.1.property w.2)) :=
    hcF.comp (f := fun w : Icc a z × Z => (w.1, w.2.val.2))
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd).snd)
  obtain ⟨hV, hcV⟩ := d.heatPotential_variable_endpoints_observations b g hJ₀ hJ hg Q N m
    hKJ hJJ₀ f hf hc (fun w : Z => w.val.2.1.val) (fun w : Z => w.val.1.val)
    (continuous_subtype_val.comp continuous_subtype_val.snd.fst)
    (continuous_subtype_val.comp continuous_subtype_val.fst)
    (fun w => w.val.2.1.property) (fun w => w.val.1.property) (fun w => w.property.le)
  let T : Set (ℝ × (ℝ × M)) := {p | p.2.1 < p.1 ∧ p.1 ∈ J}
  have hT : IsOpen T := (isOpen_lt continuous_snd.fst continuous_fst).inter
    (hJ.preimage continuous_fst)
  let P : (ℝ × (ℝ × M)) → M → ℝ := fun p x =>
    normalParametrix g d.coefficients d.domain d.radius N p.2.1 (p.1, p.2.2, x)
  have hjP : ContMDiffOn ((𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I)).prod I) 𝓘(ℝ, ℝ) m
      (Function.uncurry P) (T ×ˢ univ) := by
    have hh := (contMDiffOn_normalParametrix g d.coefficients d.isOpen_domain d.base
      d.radius N d.smooth_phase (fun j _ => d.smooth_coefficients j) d.cutoff_zero).of_le
      (show (m : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)
    have hmap : ContMDiff ((𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I)).prod I)
        (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (I.prod I))) m
        (fun w : (ℝ × (ℝ × M)) × M => (w.1.2.1, w.1.1, w.1.2.2, w.2)) :=
      contMDiff_fst.snd.fst.prodMk
        (contMDiff_fst.fst.prodMk (contMDiff_fst.snd.snd.prodMk contMDiff_snd))
    apply hh.comp hmap.contMDiffOn
    intro w hw
    exact ⟨hw.1.1, d.full_base _ hw.1.2 w.1.2.2⟩
  have hP (p : ℝ × (ℝ × M)) (hp : p ∈ T) : ContMDiff I 𝓘(ℝ, ℝ) m (P p) :=
    contMDiff_manifold_parameter_slice hjP hp
  have hcP := continuousOn_finiteChartJetFamily_of_manifold_contMDiff d.cores m hT P hP hjP
  let k (w : Z) : ℝ × (ℝ × M) := (w.val.1.val, w.val.2.1.val, w.val.2.2)
  have hk : Continuous k :=
    (continuous_subtype_val.comp continuous_subtype_val.fst).prodMk
      ((continuous_subtype_val.comp continuous_subtype_val.snd.fst).prodMk
        continuous_subtype_val.snd.snd)
  have hkT (w : Z) : k w ∈ T := ⟨w.property, hKJ w.val.1.property⟩
  have hcP' : Continuous (fun w : Z =>
      finiteChartJetObservation d.cores m (P (k w)) (hP (k w) (hkT w))) := by
    apply (hcP.comp_continuous (f := k) hk hkT).congr
    intro w
    exact finiteChartJetFamily_eq d.cores m T P hP (hkT w) (hP (k w) (hkT w))
  let V (w : Z) := d.heatPotential b g Q N w.val.2.1.val w.val.1.val (fun r => f r w)
  have hK (w : Z) : ContMDiff I 𝓘(ℝ, ℝ) m
      (fun x => d.correctedKernel b q₀ g Q N a z w.val.2.1.val
        (w.val.1.val, w.val.2.2, x)) := (hP (k w) (hkT w)).add (hV w)
  refine ⟨hK, (hcP'.add hcV).congr ?_⟩
  intro w
  exact (finiteChartJetObservation_add d.cores m (P (k w)) (V w)
    (hP (k w) (hkT w)) (hV w)).symm

/-- One fixed original classical kernel has jointly continuous actual
spatial observations at every finite order while both times and the earlier
pole vary. Auxiliary higher truncations are identified by genuine uniqueness. -/
theorem NormalParametrixAtlas.correctedKernel_joint_spatial_observations_all_orders
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (q₀ : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b g Q J₀ J) {m N : ℕ}
    (hN : (2 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2)
    {a z : ℝ} (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀)
    : ∃ hK : ∀ w : {w : Icc a z × (Icc a z × M) | w.2.1.val < w.1.val},
        ContMDiff I 𝓘(ℝ, ℝ) m
          (fun x => d.correctedKernel b q₀ g Q N a z w.val.2.1.val
            (w.val.1.val, w.val.2.2, x)),
      Continuous (fun w : {w : Icc a z × (Icc a z × M) | w.2.1.val < w.1.val} =>
        finiteChartJetObservation d.cores m
          (fun x => d.correctedKernel b q₀ g Q N a z w.val.2.1.val
            (w.val.1.val, w.val.2.2, x)) (hK w)) := by
  let N' := m + Module.finrank ℝ E + 4
  have hN' : (m : ℝ) < (N' : ℝ) - (Module.finrank ℝ E : ℝ) / 2 := by
    simp only [N', Nat.cast_add, Nat.cast_ofNat]
    have hn := Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)
    linarith
  have hN₂' : (2 : ℝ) < (N' : ℝ) - (Module.finrank ℝ E : ℝ) / 2 := by
    simp only [N', Nat.cast_add, Nat.cast_ofNat]
    have hn := Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)
    have hm := Nat.cast_nonneg (α := ℝ) m
    linarith
  obtain ⟨hK', hcK'⟩ := d.correctedKernel_joint_spatial_observations b q₀ g hJ₀ hJ hg Q hQ
    hN' hKJ hJJ₀
  let Z := {w : Icc a z × (Icc a z × M) | w.2.1.val < w.1.val}
  have he (w : Z) : (fun x => d.correctedKernel b q₀ g Q N' a z w.val.2.1.val
      (w.val.1.val, w.val.2.2, x)) =
      (fun x => d.correctedKernel b q₀ g Q N a z w.val.2.1.val
        (w.val.1.val, w.val.2.2, x)) := by
    funext x
    exact d.correctedKernel_eq_of_choices b b q₀ q₀ g hJ₀ hJ hg Q hQ d hN₂' hN hKJ hJJ₀
      w.val.2.1.property w.val.1.property w.property w.val.2.2 x
  have hK (w : Z) : ContMDiff I 𝓘(ℝ, ℝ) m
      (fun x => d.correctedKernel b q₀ g Q N a z w.val.2.1.val
        (w.val.1.val, w.val.2.2, x)) := he w ▸ hK' w
  exact ⟨hK, hcK'.congr (fun w =>
    finiteChartJetObservation_congr d.cores m (hK' w) (hK w) (he w))⟩

/-- The actual corrected kernel is jointly continuous in both times and
both spatial poles on the entire original positive-gap domain. -/
theorem NormalParametrixAtlas.correctedKernel_continuous_joint
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (q₀ : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b g Q J₀ J) {N : ℕ}
    (hN : (0 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2)
    {a z : ℝ} (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀)
    : ContinuousOn (fun p : (ℝ × M) × (ℝ × M) =>
        d.correctedKernel b q₀ g Q N a z p.2.1 (p.1.1, p.2.2, p.1.2))
      (RicciFlow.Analysis.Heat.Evolving.kernelDomain M a z) := by
  obtain ⟨hK, hcK⟩ := d.correctedKernel_joint_spatial_observations b q₀ g hJ₀ hJ hg Q hQ
    (m := 0) (by simpa only [Nat.cast_zero] using hN) hKJ hJJ₀
  let Z := {w : Icc a z × (Icc a z × M) | w.2.1.val < w.1.val}
  have hh := continuous_uncurry_of_finiteChartObservation d.cores d.cover 0
    (fun w : Z => fun x => d.correctedKernel b q₀ g Q N a z w.val.2.1.val
      (w.val.1.val, w.val.2.2, x)) hK hcK
  rw [continuousOn_iff_continuous_domRestrict]
  let D := RicciFlow.Analysis.Heat.Evolving.kernelDomain M a z
  let k : D → Z × M := fun p =>
    (⟨(⟨p.val.1.1, p.property.1.trans p.property.2.1.le, p.property.2.2⟩,
      (⟨p.val.2.1, p.property.1, p.property.2.1.le.trans p.property.2.2⟩, p.val.2.2)),
      p.property.2.1⟩, p.val.1.2)
  have hk : Continuous k :=
    ((((continuous_subtype_val.fst.fst).subtype_mk _).prodMk
      (((continuous_subtype_val.snd.fst).subtype_mk _).prodMk
        continuous_subtype_val.snd.snd)).subtype_mk _).prodMk continuous_subtype_val.fst.snd
  exact hh.comp (f := k) hk

end HeatParametrix
