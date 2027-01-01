import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-! Real ambient isometries on the literal L2 product norm and their restrictions.
No Sobolev carrier, norm, or density assumption is introduced here. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace IndexTheory.Index.GraphAmbientRealConjugation
open Set
open scoped ENNReal

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- An involutive real linear isometry is an isometric equivalence with itself as inverse. -/
def involutiveEquiv (c : X →ₗᵢ[ℝ] X) (hc : Function.Involutive c) : X ≃ₗᵢ[ℝ] X where
  toLinearEquiv := { c.toLinearMap with invFun := c, left_inv := hc, right_inv := hc }
  norm_map' := c.norm_map

variable {J : Type*} [Fintype J] {Y : J → Type*}
  [∀ j, NormedAddCommGroup (Y j)] [∀ j, NormedSpace ℝ (Y j)]

/-- Componentwise real conjugation preserves the original `WithLp 2` / `PiLp 2` norm. -/
def ambient (cX : X →ₗᵢ[ℝ] X) (cY : ∀ j, Y j →ₗᵢ[ℝ] Y j)
    (hY : ∀ j, Function.Involutive (cY j)) :
    WithLp 2 (X × PiLp 2 Y) →ₗᵢ[ℝ] WithLp 2 (X × PiLp 2 Y) :=
  cX.withLpProdMap 2
    (LinearIsometryEquiv.piLpCongrRight 2 (fun j => involutiveEquiv (cY j) (hY j))).toLinearIsometry

theorem ambient_fst (cX : X →ₗᵢ[ℝ] X) (cY : ∀ j, Y j →ₗᵢ[ℝ] Y j)
    (hY : ∀ j, Function.Involutive (cY j)) (x : WithLp 2 (X × PiLp 2 Y)) :
    (ambient cX cY hY x).fst = cX x.fst := rfl

theorem ambient_snd (cX : X →ₗᵢ[ℝ] X) (cY : ∀ j, Y j →ₗᵢ[ℝ] Y j)
    (hY : ∀ j, Function.Involutive (cY j)) (x : WithLp 2 (X × PiLp 2 Y)) (j : J) :
    (ambient cX cY hY x).snd j = cY j (x.snd j) := rfl

theorem ambient_involutive (cX : X →ₗᵢ[ℝ] X) (cY : ∀ j, Y j →ₗᵢ[ℝ] Y j)
    (hX : Function.Involutive cX) (hY : ∀ j, Function.Involutive (cY j)) :
    Function.Involutive (ambient cX cY hY) := by
  intro x
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · exact hX x.fst
  · exact PiLp.ext fun j => hY j (x.snd j)

/-- Intertwining on the actual smooth graph implies invariance of its closure. -/
theorem mapsTo_closure_range {S : Type*} (c : X →ₗᵢ[ℝ] X) (e : S → X) (k : S → S)
    (he : ∀ s, c (e s) = e (k s)) :
    MapsTo c (closure (range e)) (closure (range e)) := by
  have h : MapsTo c (range e) (range e) := by
    rintro _ ⟨s, rfl⟩
    exact ⟨k s, (he s).symm⟩
  exact h.closure c.continuous

/-- Restriction uses exactly the inherited submodule norm. -/
def restrictInvariant (p : Submodule ℝ X) (c : X →ₗᵢ[ℝ] X)
    (hp : MapsTo c (p : Set X) p) : p →ₗᵢ[ℝ] p where
  toLinearMap := (c.toLinearMap.domRestrict p).codRestrict p (fun x => hp x.property)
  norm_map' x := c.norm_map x

theorem restrictInvariant_coe (p : Submodule ℝ X) (c : X →ₗᵢ[ℝ] X)
    (hp : MapsTo c (p : Set X) p) (x : p) :
    (restrictInvariant p c hp x : X) = c x := rfl

theorem restrictInvariant_involutive (p : Submodule ℝ X) (c : X →ₗᵢ[ℝ] X)
    (hp : MapsTo c (p : Set X) p) (hc : Function.Involutive c) :
    Function.Involutive (restrictInvariant p c hp) := by
  intro x
  exact Subtype.ext (hc x)

section Lp
open MeasureTheory
variable {α F G : Type*} [MeasurableSpace α]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure α)

/-- The ordinary Lp action of a real linear isometry preserves its original norm. -/
def lpIsometry (T : F →ₗᵢ[ℝ] G) : Lp F p μ →ₗᵢ[ℝ] Lp G p μ where
  toLinearMap := (T.toContinuousLinearMap.compLpL p μ).toLinearMap
  norm_map' u := by
    rw [Lp.norm_def, Lp.norm_def]
    apply congrArg ENNReal.toReal
    apply eLpNorm_congr_norm_ae (Lp.memLp _).aestronglyMeasurable
      (Lp.memLp u).aestronglyMeasurable
    filter_upwards [T.toContinuousLinearMap.coeFn_compLpL u] with x hx
    exact (congrArg norm hx).trans (T.norm_map (u x))

theorem lpIsometry_apply_ae (T : F →ₗᵢ[ℝ] G) (u : Lp F p μ) :
    (lpIsometry p μ T u : α → G) =ᵐ[μ] fun x => T (u x) :=
  T.toContinuousLinearMap.coeFn_compLpL u

theorem lpIsometry_involutive (T : F →ₗᵢ[ℝ] F) (hT : Function.Involutive T) :
    Function.Involutive (lpIsometry p μ T) := by
  intro u
  apply Lp.ext
  filter_upwards [lpIsometry_apply_ae p μ T (lpIsometry p μ T u),
    lpIsometry_apply_ae p μ T u] with x hx hy
  exact hx.trans ((congrArg T hy).trans (hT (u x)))
end Lp

end IndexTheory.Index.GraphAmbientRealConjugation
