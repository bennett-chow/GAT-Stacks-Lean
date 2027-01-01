/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted projection of the complementary tests for a weak initial current.
-/
import RegularCurrent
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.TypeOneOne
import RicciFlow.Analysis.Complex.CanonicalKahlerParallelism

/-! # Testing a weak initial current in bidegree (n−1,n−1)

On a complex n-manifold the other possible components of a real
(2n−2)-form have bidegrees (n,n−2) and (n−2,n). The pullback by J
acts by −1 on these and by 1 on the middle component. Averaging with
this pullback preserves both top forms in the initial condition.
-/

noncomputable section
open Set Filter MeasureTheory Bundle IsManifold Manifold
open ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.DifferentialForm
open DifferentialGeometry.ComplexDifferential
open scoped Manifold ContDiff Topology

namespace MMPCheck

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace V] [ChartedSpace E V] [IsManifold 𝓘(ℂ, E) ∞ V]
    {m n : ℕ}

attribute [local instance] ComplexManifold.realIsManifold
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)
local notation "J" => canonicalRealTangentJ (E := E) (M := V)

/-- The initial trace tested only on compactly supported real complementary
forms fixed by pullback in every tangent slot by the complex structure. -/
def InvariantCurrentTests (b : Module.Basis (Fin (n * 2)) ℝ E) (hm : m + 2 = n * 2)
    (ωₜ : ℝ → Form E V 2) (A : Form E V 2) (u : V → ℝ) : Prop :=
  ∀ σ : TestForm E V m, jPullback jPullbackSmooth σ.val = σ.val →
    Tendsto (fun s => topIntegral b (castForm (by omega) (wedge (ωₜ s) σ.val)))
      (𝓝[>] 0) (𝓝 (currentValue jPullbackSmooth b hm A u σ.val))

private theorem fundamental_fixed (g : SmoothRiemannianMetric II V)
    (hg : CanonicalKahler.Hermitian g) :
    jPullback jPullbackSmooth (canonicalFundamentalForm g) = canonicalFundamentalForm g := by
  apply ContMDiffSection.ext
  intro x
  ext v
  have hv : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
  have hj : (fun i => J x (v i)) = ![J x (v 0), J x (v 1)] := by
    funext i
    fin_cases i <;> rfl
  change canonicalFundamentalForm g x (fun i => J x (v i)) = canonicalFundamentalForm g x v
  rw [hj, hv]
  exact g.fundamentalForm_invariant J canonicalRealTangentJ_sq hg x (v 0) (v 1)

variable [FiniteDimensional ℂ E]

/-- For Hermitian slices and a closed real (1,1) background the invariant
tests give exactly the same weak initial trace as all real tests. -/
theorem regular_current_iff_invariant (b : Module.Basis (Fin (n * 2)) ℝ E)
    (hm : m + 2 = n * 2) {T : ℝ} (hT : 0 < T)
    {g : ℝ → SmoothRiemannianMetric II V} {A : Form E V 2} {u : V → ℝ}
    (hA : IsClosedReal11 A) (hg : ∀ s ∈ Ioo 0 T, CanonicalKahler.Hermitian (g s)) :
    RegularCurrentTests b hm (fun s => canonicalFundamentalForm (g s)) A u ↔
      InvariantCurrentTests b hm (fun s => canonicalFundamentalForm (g s)) A u := by
  refine ⟨fun h σ _ => h σ, ?_⟩
  intro h σ
  let P : Form E V m := (2 : ℝ)⁻¹ • (σ.val + jPullback jPullbackSmooth σ.val)
  have hp : IsTestForm P := by
    obtain ⟨K, hK, hs⟩ := σ.property
    exact ⟨K, hK, VanishesOff.smul _ (hs.add (vanishesOff_jPullback jPullbackSmooth hs))⟩
  have hfix : jPullback jPullbackSmooth P = P := by
    have he : Even m := ⟨n - 1, by omega⟩
    unfold P
    rw [jPullback_smul, jPullback_add, jPullback_jPullback, he.neg_one_pow, one_smul, add_comm]
  have havg (α : Form E V (n * 2)) : (2 : ℝ)⁻¹ • (α + α) = α := by
    rw [← two_smul ℝ, smul_smul, inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), one_smul]
  have hpair (θ : Form E V 2) (hθ : jPullback jPullbackSmooth θ = θ) :
      castForm (by omega : 2 + m = n * 2) (wedge θ P) =
        castForm (by omega) (wedge θ σ.val) := by
    have hJ : castForm (by omega : 2 + m = n * 2)
        (wedge θ (jPullback jPullbackSmooth σ.val)) = castForm (by omega) (wedge θ σ.val) := by
      conv_lhs => rw [← hθ]
      rw [← jPullback_wedge, ← jPullback_castForm, jPullback_eq_self_of_basis jPullbackSmooth b]
    unfold P
    rw [wedge_smul, wedge_add, castForm_smul, castForm_add, hJ, havg]
  have hd : castForm hm (formDdc jPullbackSmooth P) =
      castForm hm (formDdc jPullbackSmooth σ.val) := by
    unfold P
    rw [formDdc_smul, formDdc_add, castForm_smul, castForm_add, formDdc_jPullback,
      ← jPullback_castForm, jPullback_eq_self_of_basis jPullbackSmooth b, havg]
  have hi : currentValue jPullbackSmooth b hm A u P =
      currentValue jPullbackSmooth b hm A u σ.val := by
    unfold currentValue
    rw [hpair A (jPullback_eq_self_of_isClosedReal11 jPullbackSmooth hA), hd]
  rw [← hi]
  apply (h ⟨P, hp⟩ hfix).congr'
  filter_upwards [Ioo_mem_nhdsGT hT] with s hs
  exact congrArg (topIntegral b) (hpair _ (fundamental_fixed (g s) (hg s hs)))

end MMPCheck
end
