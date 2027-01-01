import IndexTheory.Analysis.FibreIsometry
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Transporting kernels to a Euclidean fibre

For a continuous, symmetric, positive-definite family of pairings `P_x` on a finite-dimensional
space `V`, the fibre isometry `B_x : V → ℝᴺ` (`exists_fibre_isometry`, `⟪B_x u, B_x v⟫ = P_x(u, v)`) is
invertible, with continuous inverse. A kernel `E(x, y)` on `V` becomes `k(x, y) = B_x E(x, y) B_y⁻¹` on
`ℝᴺ`; `P`-symmetry of `E` becomes `k(y, x) = k(x, y)†`, kernel composition is preserved, and the
diagonal traces agree.
-/

noncomputable section

open Set Filter Topology MeasureTheory
open scoped InnerProductSpace

namespace IndexTheory

namespace FibreTransport

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Continuous, symmetric, positive-definite fibre pairings. -/
structure PosPairing (P : X → V →L[ℝ] V →L[ℝ] ℝ) : Prop where
  cont : Continuous P
  symm : ∀ x u v, P x u v = P x v u
  pos : ∀ x u, u ≠ 0 → 0 < P x u u

/-- The Euclidean model fibre. -/
abbrev Fib (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] : Type :=
  EuclideanSpace ℝ (Fin (Module.finrank ℝ V))

variable {P : X → V →L[ℝ] V →L[ℝ] ℝ} (hP : PosPairing P)

include hP in
omit [CompactSpace X] [FiniteDimensional ℝ V] in
theorem PosPairing.nonneg (x : X) (u : V) : 0 ≤ P x u u := by
  by_cases hu : u = 0
  · simp [hu]
  · exact (hP.pos x u hu).le

/-- The fibre isometry. -/
def B : X → V →L[ℝ] Fib V :=
  (exists_fibre_isometry P hP.cont hP.symm hP.nonneg).choose

theorem continuous_B : Continuous (B hP) :=
  (exists_fibre_isometry P hP.cont hP.symm hP.nonneg).choose_spec.1

theorem inner_B (x : X) (u v : V) : ⟪B hP x u, B hP x v⟫_ℝ = P x u v :=
  (exists_fibre_isometry P hP.cont hP.symm hP.nonneg).choose_spec.2 x u v

theorem B_injective (x : X) : Function.Injective (B hP x) := by
  intro u v h
  by_contra hne
  have hpos := hP.pos x (u - v) (sub_ne_zero.mpr hne)
  have h0 : B hP x (u - v) = 0 := by rw [map_sub, h, sub_self]
  rw [← inner_B hP, h0, inner_zero_left] at hpos
  exact lt_irrefl _ hpos

/-- A fixed identification of the model fibre with `V`. -/
def φ : Fib V ≃L[ℝ] V := ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin

/-- `φ ∘ B_x`, an invertible endomorphism of `V`. -/
def A (x : X) : V →L[ℝ] V := ((φ : Fib V ≃L[ℝ] V) : Fib V →L[ℝ] V).comp (B hP x)

theorem A_injective (x : X) : Function.Injective (A hP x) := fun _ _ h =>
  B_injective hP x ((φ : Fib V ≃L[ℝ] V).injective h)

theorem isUnit_A (x : X) : IsUnit (A hP x) := by
  set e : V ≃L[ℝ] V := LinearEquiv.toContinuousLinearEquiv
    (LinearMap.linearEquivOfInjective (A hP x).toLinearMap (A_injective hP x) rfl)
  refine ⟨(ContinuousLinearEquiv.unitsEquiv ℝ V).symm e, ?_⟩
  ext v
  rfl

/-- The inverse fibre map. -/
def Binv (x : X) : Fib V →L[ℝ] V :=
  (Ring.inverse (A hP x)).comp ((φ : Fib V ≃L[ℝ] V) : Fib V →L[ℝ] V)

theorem Binv_B (x : X) (u : V) : Binv hP x (B hP x u) = u := by
  have h := Ring.inverse_mul_cancel (A hP x) (isUnit_A hP x)
  have := congrArg (fun T : V →L[ℝ] V => T u) h
  exact this

theorem B_Binv (x : X) (w : Fib V) : B hP x (Binv hP x w) = w := by
  have h := Ring.mul_inverse_cancel (A hP x) (isUnit_A hP x)
  have h2 := congrArg (fun T : V →L[ℝ] V => T ((φ : Fib V ≃L[ℝ] V) w)) h
  exact (φ : Fib V ≃L[ℝ] V).injective h2

theorem continuous_Binv : Continuous (Binv hP) := by
  have hA : Continuous (A hP) := continuous_const.clm_comp (continuous_B hP)
  have hinv : Continuous fun x => Ring.inverse (A hP x) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    obtain ⟨u, hu⟩ := isUnit_A hP x
    have h := NormedRing.inverse_continuousAt u
    rw [hu] at h
    exact h.comp hA.continuousAt
  exact hinv.clm_comp continuous_const

theorem inner_B_left (x : X) (a : V) (w : Fib V) :
    ⟪B hP x a, w⟫_ℝ = P x a (Binv hP x w) := by
  conv_lhs => rw [← B_Binv hP x w]
  exact inner_B hP x a _

/-- The transported kernel `k(x, y) = B_x E(x, y) B_y⁻¹`. -/
def tk (E : X → X → (V →L[ℝ] V)) (x y : X) : Fib V →L[ℝ] Fib V :=
  (B hP x).comp ((E x y).comp (Binv hP y))

theorem tk_apply (E : X → X → (V →L[ℝ] V)) (x y : X) (u : Fib V) :
    tk hP E x y u = B hP x (E x y (Binv hP y u)) := rfl

theorem continuous_tk {E : X → X → (V →L[ℝ] V)} (hE : Continuous fun p : X × X => E p.1 p.2) :
    Continuous fun p : X × X => tk hP E p.1 p.2 :=
  ((continuous_B hP).comp continuous_fst).clm_comp
    (hE.clm_comp ((continuous_Binv hP).comp continuous_snd))

/-- `P`-symmetry of `E` gives `k(y, x) = k(x, y)†`. -/
theorem tk_symm {E : X → X → (V →L[ℝ] V)}
    (hsym : ∀ y y' b b', P y b (E y y' b') = P y' b' (E y' y b)) (x y : X) :
    tk hP E y x = ContinuousLinearMap.adjoint (tk hP E x y) := by
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro u w
  rw [tk_apply, inner_B_left, real_inner_comm, tk_apply, inner_B_left, hP.symm, hsym, hP.symm]

/-- The diagonal traces agree. -/
theorem trace_tk (E : X → X → (V →L[ℝ] V)) (x : X) :
    LinearMap.trace ℝ (Fib V) (tk hP E x x).toLinearMap =
      LinearMap.trace ℝ V (E x x).toLinearMap := by
  have h1 : (tk hP E x x).toLinearMap =
      (B hP x).toLinearMap ∘ₗ ((E x x).toLinearMap ∘ₗ (Binv hP x).toLinearMap) := rfl
  rw [h1, ← LinearMap.trace_comp_comm']
  congr 1
  refine LinearMap.ext fun v => ?_
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, Binv_B]

variable [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
  [IsFiniteMeasure μ]

omit [FiniteDimensional ℝ V] in
theorem integrable_of_continuous'' {G : Type*} [NormedAddCommGroup G]
    [SecondCountableTopologyEither X G] {f : X → G} (hf : Continuous f) :
    Integrable f μ := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.mono' (integrable_const M) hf.aestronglyMeasurable
    (Eventually.of_forall fun x => hM x (mem_univ x))

/-- Kernel composition is preserved by the transport. -/
theorem tk_comp {E₁ E₂ : X → X → (V →L[ℝ] V)} (hE₁ : Continuous fun p : X × X => E₁ p.1 p.2)
    (hcomp : ∀ x z, E₂ x z = ∫ y, (E₁ x y).comp (E₁ y z) ∂μ) (x z : X) :
    tk hP E₂ x z = ∫ y, (tk hP E₁ x y).comp (tk hP E₁ y z) ∂μ := by
  have hc1 : Continuous fun y => (E₁ x y).comp (E₁ y z) :=
    (hE₁.comp (continuous_const.prodMk continuous_id : Continuous fun y : X => (x, y))).clm_comp
      (hE₁.comp (continuous_id.prodMk continuous_const : Continuous fun y : X => (y, z)))
  have htk := continuous_tk hP hE₁
  have hc2 : Continuous fun y => (tk hP E₁ x y).comp (tk hP E₁ y z) :=
    (htk.comp (continuous_const.prodMk continuous_id : Continuous fun y : X => (x, y))).clm_comp
      (htk.comp (continuous_id.prodMk continuous_const : Continuous fun y : X => (y, z)))
  ext1 u
  rw [ContinuousLinearMap.integral_apply (integrable_of_continuous'' μ hc2) u, tk_apply, hcomp,
    ContinuousLinearMap.integral_apply (integrable_of_continuous'' μ hc1),
    ← (B hP x).integral_comp_comm ((integrable_of_continuous'' μ hc1).apply_continuousLinearMap _)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [ContinuousLinearMap.comp_apply, tk_apply, Binv_B]

end FibreTransport

end IndexTheory
