import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Normed.Module.Alternating.Basic

/-! Infinitesimal determinant action, realized on actual alternating forms.
The positive slot action is the transpose of the action on top exterior vectors;
it is the negative of the usual contragredient infinitesimal action on forms. -/
namespace AlternatingMap
open scoped BigOperators
open Function
variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [Fintype ι] [DecidableEq ι]

/-- Insert an endomorphism in each argument and add. -/
def slotAction (A : M →ₗ[R] M) (ω : M [⋀^ι]→ₗ[R] R) : M [⋀^ι]→ₗ[R] R where
  toMultilinearMap := ∑ i, ω.toMultilinearMap.compLinearMap
    (Function.update (fun _ : ι => LinearMap.id) i A)
  map_eq_zero_of_eq' v i j hv hij := by
    simp only [MultilinearMap.toFun_eq_coe, sum_apply, MultilinearMap.compLinearMap_apply]
    change (∑ k, ω (fun l => (Function.update (fun _ : ι => LinearMap.id) k A l) (v l))) = 0
    have hterm (k : ι) :
        (fun l => (Function.update (fun _ : ι => LinearMap.id) k A l) (v l)) =
          Function.update v k (A (v k)) := by
      ext l
      by_cases h : l = k <;> simp [h]
    simp_rw [hterm]
    have hz (k : ι) (hki : k ≠ i) (hkj : k ≠ j) :
        ω (Function.update v k (A (v k))) = 0 := by
      apply ω.map_eq_zero_of_eq _ _ hij
      simpa [Function.update_of_ne hki.symm, Function.update_of_ne hkj.symm] using hv
    rw [← Finset.sum_subset (Finset.subset_univ ({i,j} : Finset ι))
      (fun k _ hk => hz k (by intro h; apply hk; simp [h])
        (by intro h; apply hk; simp [h]))]
    rw [Finset.sum_pair hij]
    have heq : (Function.update v i (A (v i))) ∘ Equiv.swap i j =
        Function.update v j (A (v j)) := by
      ext k
      by_cases hi : k = i
      · subst k; simp [hij, hij.symm, hv]
      by_cases hj : k = j
      · subst k; simp [hv]
      · simp [hi, hj, Equiv.swap_apply_of_ne_of_ne hi hj]
    have hs := ω.map_add_swap (Function.update v i (A (v i))) hij
    rwa [heq] at hs

@[simp] theorem slotAction_apply (A : M →ₗ[R] M) (ω : M [⋀^ι]→ₗ[R] R) (v : ι → M) :
    slotAction A ω v = ∑ i, ω (Function.update v i (A (v i))) := by
  simp only [slotAction, AlternatingMap.coe_mk, sum_apply,
    MultilinearMap.compLinearMap_apply]
  change (∑ i, ω (fun l => (Function.update (fun _ : ι => LinearMap.id) i A l) (v l))) = _
  congr 1
  funext i
  congr 1
  ext l
  by_cases h : l = i <;> simp [h]

theorem slotAction_basis (A : M →ₗ[R] M) (ω : M [⋀^ι]→ₗ[R] R)
    (b : Module.Basis ι R M) : slotAction A ω b =
      (LinearMap.trace R M A) * ω b := by
  rw [slotAction_apply, LinearMap.trace_eq_matrix_trace R b, Matrix.trace, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [← b.sum_repr (A (b i)), ω.map_update_sum]
  simp_rw [ω.map_update_smul]
  rw [Finset.sum_eq_single i]
  · simp [LinearMap.toMatrix_apply]
  · intro j _ hji
    rw [ω.map_update_self b hji.symm, smul_zero]
  · simp

/-- The actual top alternating-form slot action is scalar multiplication by trace. -/
theorem slotAction_eq_trace_smul (A : M →ₗ[R] M) (ω : M [⋀^ι]→ₗ[R] R)
    (b : Module.Basis ι R M) : slotAction A ω = LinearMap.trace R M A • ω := by
  calc
    slotAction A ω = (LinearMap.trace R M A * ω b) • b.det := by
      rw [← slotAction_basis A ω b]; exact (slotAction A ω).eq_smul_basis_det b
    _ = LinearMap.trace R M A • ω := by
      rw [← smul_smul, ← ω.eq_smul_basis_det b]

end AlternatingMap

namespace ContinuousAlternatingMap
open scoped BigOperators
variable {𝕜 E ι : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [Fintype ι] [DecidableEq ι]

/-- The positive slot action, with its continuity inherited from finite sums. -/
def slotAction (A : E →L[𝕜] E) (ω : E [⋀^ι]→L[𝕜] 𝕜) : E [⋀^ι]→L[𝕜] 𝕜 where
  toAlternatingMap := AlternatingMap.slotAction A.toLinearMap ω.toAlternatingMap
  cont := by
    change Continuous (fun v => AlternatingMap.slotAction A.toLinearMap ω.toAlternatingMap v)
    simp_rw [AlternatingMap.slotAction_apply]
    apply continuous_finsetSum
    intro i _
    apply ω.cont.comp
    apply continuous_pi
    intro j
    by_cases h : j = i
    · subst j; simpa [Function.comp_def] using A.continuous.comp (continuous_apply i)
    · simpa [Function.update_of_ne h] using continuous_apply j

@[simp] theorem slotAction_apply (A : E →L[𝕜] E) (ω : E [⋀^ι]→L[𝕜] 𝕜) (v : ι → E) :
    slotAction A ω v = ∑ i, ω (Function.update v i (A (v i))) :=
  AlternatingMap.slotAction_apply A.toLinearMap ω.toAlternatingMap v

theorem slotAction_eq_trace_smul (A : E →L[𝕜] E) (ω : E [⋀^ι]→L[𝕜] 𝕜)
    (b : Module.Basis ι 𝕜 E) : slotAction A ω = LinearMap.trace 𝕜 E A.toLinearMap • ω := by
  ext v
  exact congrArg (fun f : E [⋀^ι]→ₗ[𝕜] 𝕜 => f v)
    (AlternatingMap.slotAction_eq_trace_smul A.toLinearMap ω.toAlternatingMap b)

/-- The slot action as a continuous endomorphism of the top-form line. -/
def slotActionCLM (A : E →L[𝕜] E) (b : Module.Basis ι 𝕜 E) :
    (E [⋀^ι]→L[𝕜] 𝕜) →L[𝕜] (E [⋀^ι]→L[𝕜] 𝕜) where
  toFun := slotAction A
  map_add' ω η := by simp only [slotAction_eq_trace_smul A _ b, smul_add]
  map_smul' c ω := by
    simp only [RingHom.id_apply]
    rw [slotAction_eq_trace_smul A _ b, slotAction_eq_trace_smul A _ b]
    exact smul_comm _ _ _
  cont := by
    have h : slotAction A = fun ω => LinearMap.trace 𝕜 E A.toLinearMap • ω :=
      funext fun ω => slotAction_eq_trace_smul A ω b
    rw [h]
    exact (continuous_id : Continuous (fun ω : E [⋀^ι]→L[𝕜] 𝕜 => ω)).const_smul
      (LinearMap.trace 𝕜 E A.toLinearMap)

@[simp] theorem slotActionCLM_apply (A : E →L[𝕜] E) (b : Module.Basis ι 𝕜 E)
    (ω : E [⋀^ι]→L[𝕜] 𝕜) : slotActionCLM A b ω = slotAction A ω := rfl

theorem slotActionCLM_eq_trace_smul (A : E →L[𝕜] E) (b : Module.Basis ι 𝕜 E) :
    slotActionCLM A b = LinearMap.trace 𝕜 E A.toLinearMap • ContinuousLinearMap.id 𝕜 _ := by
  ext ω v
  exact congrArg (fun f : E [⋀^ι]→L[𝕜] 𝕜 => f v) (slotAction_eq_trace_smul A ω b)

/-- The transpose action on the dual of top forms, hence on the anticanonical line.
Positive transpose is appropriate here: the canonical covector connection itself
has the negative of the positive slot action. -/
def dualSlotActionCLM (A : E →L[𝕜] E) (b : Module.Basis ι 𝕜 E) :
    ((E [⋀^ι]→L[𝕜] 𝕜) →L[𝕜] 𝕜) →L[𝕜] ((E [⋀^ι]→L[𝕜] 𝕜) →L[𝕜] 𝕜) where
  toFun ℓ := ℓ.comp (slotActionCLM A b)
  map_add' _ _ := by ext ω; rfl
  map_smul' _ _ := by ext ω; rfl
  cont := by
    rw [slotActionCLM_eq_trace_smul A b]
    have h : (fun ℓ : (E [⋀^ι]→L[𝕜] 𝕜) →L[𝕜] 𝕜 =>
        ℓ.comp (LinearMap.trace 𝕜 E A.toLinearMap • ContinuousLinearMap.id 𝕜 _)) =
        fun ℓ => LinearMap.trace 𝕜 E A.toLinearMap • ℓ := by
      funext ℓ; ext ω; simp
    rw [h]
    exact (continuous_id : Continuous
      (fun ℓ : (E [⋀^ι]→L[𝕜] 𝕜) →L[𝕜] 𝕜 => ℓ)).const_smul (LinearMap.trace 𝕜 E A.toLinearMap)

@[simp] theorem dualSlotActionCLM_apply (A : E →L[𝕜] E) (b : Module.Basis ι 𝕜 E)
    (ℓ : (E [⋀^ι]→L[𝕜] 𝕜) →L[𝕜] 𝕜) :
    dualSlotActionCLM A b ℓ = ℓ.comp (slotActionCLM A b) := rfl

theorem dualSlotActionCLM_eq_trace_smul (A : E →L[𝕜] E) (b : Module.Basis ι 𝕜 E) :
    dualSlotActionCLM A b = LinearMap.trace 𝕜 E A.toLinearMap • ContinuousLinearMap.id 𝕜 _ := by
  ext ℓ ω
  simp [slotAction_eq_trace_smul A _ b]

end ContinuousAlternatingMap
