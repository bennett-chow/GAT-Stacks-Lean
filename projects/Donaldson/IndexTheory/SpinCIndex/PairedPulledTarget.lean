import IndexTheory.SpinCIndex.ComplexPulledTarget

/-! Paired trace identities for the same pulled and target connection fields. -/

noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable {Fp : Type*} [NormedAddCommGroup Fp] [InnerProductSpace ℂ Fp] [FiniteDimensional ℂ Fp]
  {Vp : M → Type*} [TopologicalSpace (TotalSpace Fp Vp)]
  [∀ x, NormedAddCommGroup (Vp x)] [∀ x, InnerProductSpace ℂ (Vp x)]
  [FiberBundle Fp Vp] [VectorBundle ℝ Fp Vp]
  [ContMDiffVectorBundle ∞ Fp Vp I]
private local instance : InnerProductSpace ℝ Fp := InnerProductSpace.rclikeToReal ℂ Fp
private local instance : ∀ x, InnerProductSpace ℝ (Vp x) := fun x =>
  InnerProductSpace.rclikeToReal ℂ (Vp x)
private local instance : FiniteDimensional ℝ Fp := FiniteDimensional.trans ℝ ℂ Fp
variable {Fm : Type*} [NormedAddCommGroup Fm] [InnerProductSpace ℂ Fm] [FiniteDimensional ℂ Fm]
  {Vm : M → Type*} [TopologicalSpace (TotalSpace Fm Vm)]
  [∀ x, NormedAddCommGroup (Vm x)] [∀ x, InnerProductSpace ℂ (Vm x)]
  [FiberBundle Fm Vm] [VectorBundle ℝ Fm Vm]
  [ContMDiffVectorBundle ∞ Fm Vm I]
private local instance : InnerProductSpace ℝ Fm := InnerProductSpace.rclikeToReal ℂ Fm
private local instance : ∀ x, InnerProductSpace ℝ (Vm x) := fun x =>
  InnerProductSpace.rclikeToReal ℂ (Vm x)
private local instance : FiniteDimensional ℝ Fm := FiniteDimensional.trans ℝ ℂ Fm
variable (covp : CovariantDerivative I Fp Vp)
  (hcomplexp : ∀ (c : ℂ) (σ : ∀ y, Vp y) {y : M},
    MDifferentiableAt I (I.prod 𝓘(ℝ, Fp))
      (fun z => (⟨z, σ z⟩ : TotalSpace Fp Vp)) y → covp (c • σ) y = c • covp σ y)
variable (covm : CovariantDerivative I Fm Vm)
  (hcomplexm : ∀ (c : ℂ) (σ : ∀ y, Vm y) {y : M},
    MDifferentiableAt I (I.prod 𝓘(ℝ, Fm))
      (fun z => (⟨z, σ z⟩ : TotalSpace Fm Vm)) y → covm (c • σ) y = c • covm σ y)

variable
    (Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    (qp : ∀ y, Vp y ≃ₗᵢ[ℂ] Fp)
    (hp : ∀ z ∈ Φ.source, ∀ ξ : Fp, ContMDiffAt I (I.prod 𝓘(ℝ, Fp)) 1
      (fun y => (⟨y, (qp y).symm ξ⟩ : TotalSpace Fp Vp)) (Φ z))
    (hqip : ContMDiffOn (I.prod 𝓘(ℝ, Fp)) (I.prod 𝓘(ℝ, Fp)) ∞
      (fun z : M × Fp => (⟨z.1, (qp z.1).symm z.2⟩ : TotalSpace Fp Vp))
      (Φ.target ×ˢ univ))
    (qm : ∀ y, Vm y ≃ₗᵢ[ℂ] Fm)
    (hm : ∀ z ∈ Φ.source, ∀ ξ : Fm, ContMDiffAt I (I.prod 𝓘(ℝ, Fm)) 1
      (fun y => (⟨y, (qm y).symm ξ⟩ : TotalSpace Fm Vm)) (Φ z))
    (hqim : ContMDiffOn (I.prod 𝓘(ℝ, Fm)) (I.prod 𝓘(ℝ, Fm)) ∞
      (fun z : M × Fm => (⟨z.1, (qm z.1).symm z.2⟩ : TotalSpace Fm Vm))
      (Φ.target ×ˢ univ))
    (τ : ((Fp →L[ℂ] Fp) × (Fm →L[ℂ] Fm)) →L[ℝ] ℝ)

/-- Paired trace cancellation transfers through the SAME chart differential.
No separate trace-zero hypothesis on either chirality is used. -/
theorem trace_chartColumn_pair_eq_zero_of_pulled_at
    {y : M} (hy : y ∈ Φ.target)
    (htrace : ∀ v,
      τ (complexPulledColumnConnectionFormOn covp hcomplexp qp Φ Φ.source hp (Φ.symm y) v,
        complexPulledColumnConnectionFormOn covm hcomplexm qm Φ Φ.source hm (Φ.symm y) v) = 0)
    (X : TangentSpace I y) :
    τ (complexChartColumnConnectionForm covp Φ qp hqip hcomplexp y X,
      complexChartColumnConnectionForm covm Φ qm hqim hcomplexm y X) = 0 := by
  have hΦ : Φ.toOpenPartialHomeomorph.MDifferentiable 𝓘(ℝ, E) I :=
    ⟨Φ.mdifferentiableOn (by simp), Φ.symm.mdifferentiableOn (by simp)⟩
  let z : E := Φ.symm y
  have hz : z ∈ Φ.source := Φ.map_target hy
  have hyz : Φ z = y := Φ.right_inv hy
  obtain ⟨v, hv⟩ := hΦ.mfderiv_surjective hz X
  change (mfderiv 𝓘(ℝ, E) I Φ z) v = X at hv
  have ht := htrace (tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) z v)
  have hep := complexPulledColumnConnectionFormOn_eq_chartColumn covp hcomplexp qp Φ hp hqip
    hz (tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) z v)
  have hem := complexPulledColumnConnectionFormOn_eq_chartColumn covm hcomplexm qm Φ hm hqim
    hz (tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) z v)
  rw [hep, hem, ContinuousLinearEquiv.symm_apply_apply, hv, hyz] at ht
  exact ht

/-- A source-germ trace identity supplies the target-germ trace identity.
Only local hypotheses at the prescribed chart point are required. -/
theorem eventually_trace_chartColumn_pair_eq_zero_of_pulled
    {z : E} (hz : z ∈ Φ.source)
    (htrace : ∀ᶠ w in 𝓝 z, ∀ v,
      τ (complexPulledColumnConnectionFormOn covp hcomplexp qp Φ Φ.source hp w v,
        complexPulledColumnConnectionFormOn covm hcomplexm qm Φ Φ.source hm w v) = 0) :
    ∀ᶠ y in 𝓝 (Φ z), ∀ X : TangentSpace I y,
      τ (complexChartColumnConnectionForm covp Φ qp hqip hcomplexp y X,
        complexChartColumnConnectionForm covm Φ qm hqim hcomplexm y X) = 0 := by
  have hy : Φ z ∈ Φ.target := Φ.map_source hz
  have hs0 : ContinuousAt Φ.symm (Φ z) :=
    Φ.symm.toOpenPartialHomeomorph.continuousAt hy
  have hleft : Φ.symm (Φ z) = z := Φ.left_inv hz
  have hs : Tendsto Φ.symm (𝓝 (Φ z)) (𝓝 z) := by
    simpa only [hleft] using hs0.tendsto
  filter_upwards [Φ.open_target.mem_nhds hy, hs.eventually htrace] with y hyt ht X
  exact trace_chartColumn_pair_eq_zero_of_pulled_at covp hcomplexp covm hcomplexm
    Φ qp hp hqip qm hm hqim τ hyt ht X

end IndexTheory.SpinCIndex
