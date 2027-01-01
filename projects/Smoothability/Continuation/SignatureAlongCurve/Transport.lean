import Continuation.SignatureAlongCurve.Alternating
import Mathlib.Analysis.Calculus.MeanValue

/-! Actual alternating covectors are determined by their parallel values along a curve. -/
noncomputable section
open Bundle Filter Set
open scoped Manifold ContDiff Topology

namespace CovariantDerivative
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
  [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I] in
private theorem alternating_along_differentiable {k : ℕ} {γ : ℝ → M}
    {a : ∀ s, V (γ s) [⋀^Fin k]→L[ℝ] ℝ} {Z : Fin k → ∀ s, V (γ s)}
    {J : Set ℝ} {t : ℝ}
    (ha : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F [⋀^Fin k]→L[ℝ] ℝ))
      (fun s => (⟨γ s, a s⟩ : TotalSpace (F [⋀^Fin k]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin k) F V ℝ (Bundle.Trivial M ℝ)))) J t)
    (hZ : ∀ i, MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
      (fun s => (⟨γ s, Z i s⟩ : TotalSpace F V)) J t) :
    DifferentiableWithinAt ℝ (fun s => a s (fun i => Z i s)) J t := by
  let e := trivializationAt F V (γ t)
  let ea := trivializationAt (F [⋀^Fin k]→L[ℝ] ℝ)
    (Bundle.continuousAlternatingMap ℝ (Fin k) F V ℝ (Bundle.Trivial M ℝ)) (γ t)
  have he : γ t ∈ e.baseSet := mem_baseSet_trivializationAt F V (γ t)
  have hea : γ t ∈ ea.baseSet := ⟨he, mem_univ _⟩
  let b := fun s => ea.continuousLinearMapAt ℝ (γ s) (a s)
  let z := fun i s => e.continuousLinearMapAt ℝ (γ s) (Z i s)
  have hpre : ∀ᶠ s in 𝓝[J] t, γ s ∈ e.baseSet :=
    ((mdifferentiableWithinAt_totalSpace I _).mp ha).1.continuousWithinAt
      (e.open_baseSet.mem_nhds he)
  have hb : DifferentiableWithinAt ℝ b J t := by
    have hh := ((mdifferentiableWithinAt_totalSpace I _).mp ha).2
    apply (mdifferentiableWithinAt_iff_differentiableWithinAt.mp hh).congr_of_eventuallyEq
    · filter_upwards [hpre] with s hs
      exact ea.continuousLinearMapAt_apply_of_mem ℝ ⟨hs, mem_univ _⟩ (a s)
    · exact ea.continuousLinearMapAt_apply_of_mem ℝ hea (a t)
  have hz : ∀ i, DifferentiableWithinAt ℝ (z i) J t := by
    intro i
    have hh := ((mdifferentiableWithinAt_totalSpace I _).mp (hZ i)).2
    apply (mdifferentiableWithinAt_iff_differentiableWithinAt.mp hh).congr_of_eventuallyEq
    · filter_upwards [hpre] with s hs
      exact e.continuousLinearMapAt_apply_of_mem ℝ hs (Z i s)
    · exact e.continuousLinearMapAt_apply_of_mem ℝ he (Z i t)
  have hval (s : ℝ) (hs : γ s ∈ e.baseSet) :
      b s (fun i => z i s) = a s (fun i => Z i s) := by
    dsimp only [b, z]
    rw [ea.continuousLinearMapAt_apply_of_mem ℝ ⟨hs, mem_univ _⟩,
      FiberBundle.trivializationAt_continuousAlternatingMap_apply]
    simp only [ContinuousAlternatingMap.inCoordinates,
      ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def]
    simp only [Trivial.fiberBundle_trivializationAt',
      Trivial.continuousLinearMapAt_trivialization, Trivialization.continuousLinearMapAt_apply,
      ContinuousLinearMap.compContinuousAlternatingMap_coe, ContinuousLinearMap.coe_id',
      Function.comp_apply, id_eq]
    change a s (fun i => e.symmL ℝ (γ s)
      (e.continuousLinearMapAt ℝ (γ s) (Z i s))) = a s (fun i => Z i s)
    congr 1
    funext i
    exact e.symmL_continuousLinearMapAt hs (Z i s)
  apply (hb.continuousAlternatingMap_apply hz).congr_of_eventuallyEq
  · exact hpre.mono (fun s hs => (hval s hs).symm)
  · exact (hval t he).symm

/-- A parallel alternating covector evaluated on parallel vectors is constant on
any convex parameter domain. This includes degree zero and retained endpoints. -/
theorem alternating_apply_eq_of_parallel
    (cov : CovariantDerivative I F V) {k : ℕ} {γ : ℝ → M}
    {a : ∀ s, V (γ s) [⋀^Fin k]→L[ℝ] ℝ} {Z : Fin k → ∀ s, V (γ s)}
    {J : Set ℝ} (hJ : Convex ℝ J)
    (ha : MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F [⋀^Fin k]→L[ℝ] ℝ))
      (fun s => (⟨γ s, a s⟩ : TotalSpace (F [⋀^Fin k]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin k) F V ℝ (Bundle.Trivial M ℝ)))) J)
    (hZ : ∀ i, MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
      (fun s => (⟨γ s, Z i s⟩ : TotalSpace F V)) J)
    (hap : ∀ t ∈ J, (cov.alternating k).derivAlongWithin γ a J t = 0)
    (hZp : ∀ i, ∀ t ∈ J, cov.derivAlongWithin γ (Z i) J t = 0)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) :
    a s (fun i => Z i s) = a t (fun i => Z i t) := by
  apply hJ.is_const_of_fderivWithin_eq_zero
    (fun r hr => alternating_along_differentiable (ha r hr) (fun i => hZ i r hr)) _ hs ht
  intro r hr
  have h := derivAlongWithin_alternating_apply cov k γ a Z (ha r hr) (fun i => hZ i r hr)
  rw [hap r hr] at h
  have hsum : ∑ i, a r (Function.update (fun j => Z j r) i
      (cov.derivAlongWithin γ (Z i) J r)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [hZp i r hr]
    exact (a r).map_coord_zero i (Function.update_self _ _ _)
  rw [hsum, sub_zero] at h
  change (0 : ℝ) = derivWithin (fun s => a s (fun i => Z i s)) J r at h
  rw [← toSpanSingleton_derivWithin, ← h, ContinuousLinearMap.toSpanSingleton_zero]

/-- Actual parallel vector transport determines transport of every alternating covector.
The equation uses the original induced connection in every degree. -/
theorem alternating_eq_congrLeft_of_parallel
    (cov : CovariantDerivative I F V) {k : ℕ} {γ : ℝ → M} {s t : ℝ} {J : Set ℝ}
    (T : ∀ r, V (γ s) ≃L[ℝ] V (γ r))
    (hJ : Convex ℝ J) (hs : s ∈ J) (ht : t ∈ J)
    (hT : ∀ v, MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
      (fun r => (⟨γ r, T r v⟩ : TotalSpace F V)) J)
    (hTp : ∀ v, ∀ r ∈ J, cov.derivAlongWithin γ (fun q => T q v) J r = 0)
    (hTi : ∀ v, T s v = v)
    {a : ∀ r, V (γ r) [⋀^Fin k]→L[ℝ] ℝ}
    (ha : MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F [⋀^Fin k]→L[ℝ] ℝ))
      (fun r => (⟨γ r, a r⟩ : TotalSpace (F [⋀^Fin k]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin k) F V ℝ (Bundle.Trivial M ℝ)))) J)
    (hap : ∀ r ∈ J, (cov.alternating k).derivAlongWithin γ a J r = 0) :
    a t = (T t).continuousAlternatingMapCongrLeft (a s) := by
  ext v
  let w := fun i => (T t).symm (v i)
  have h := alternating_apply_eq_of_parallel cov hJ ha
    (fun i => hT (w i)) hap (fun i => hTp (w i)) hs ht
  dsimp only [w] at h
  simp only [hTi, ContinuousLinearEquiv.apply_symm_apply] at h
  exact h.symm

end CovariantDerivative
