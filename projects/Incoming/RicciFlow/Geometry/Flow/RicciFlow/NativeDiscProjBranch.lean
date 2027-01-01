/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscProjEval

/-! # Projection along the exceptional axes -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
local notation "Sc" => C^∞⟮II, M; ℝ⟯

/-- One centered divisor chart and one affine neighborhood of
its projected center. Only the projection, its pairing and the
image of the deleted locus enter the local data. -/
def nativeDiscProjectedCenter {N X : Scheme.{0}} (p : N ⟶ X)
    (Ω : TopologicalSpace.Opens M) {ι : Type*} (r : M → ι → ℝ) (Θ : Form E M 2)
    (n : ℕ) (c : M) : Prop :=
  (∃ χ : OpenPartialHomeomorph M (Model (n + 2)),
    c ∈ χ.source ∧ χ c = 0 ∧
    ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, Model (n + 2)) ∞ χ χ.source ∧
    ContMDiffOn 𝓘(ℂ, Model (n + 2)) 𝓘(ℂ, E) ∞ χ.symm χ.target ∧
    ∃ (I : Finset ι) (j : ι → Fin (n + 2)),
      Set.InjOn j (I : Set ι) ∧ nativeDiscAxisGerms r c χ I j) ∧
  ∃ (U : X.Opens) (hU : IsAffineOpen U) (_ : Nonempty U)
    (_ : IsNoetherianRing Γ(X, U)) (_ : IsIntegrallyClosed Γ(X, U)) (_ : Algebra ℂ Γ(X, U))
    (m : ℕ) (z : Fin m → Γ(X, U)) (e : M → Γ(X, U) →ₐ[ℂ] ℂ) (ρ : M → Fin m → ℂ),
    Algebra.trdeg ℂ Γ(X, U) ≤ ↑(n + 2) ∧
    ∀ᶠ q in 𝓝 c, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, Fin m → ℂ) ∞ ρ q ∧
      (ρ q = fun j => e q (z j)) ∧
      (q ∉ Ω → ¬ ∃ O : X.Opens,
        hU.fromSpec ⟨RingHom.ker (e q), RingHom.ker_isPrime (e q)⟩ ∈ O ∧ IsIso (p ∣_ O)) ∧
      ∃ H : (Fin m → ℂ) →L[ℝ] (Fin m → ℂ) →L[ℝ] ℝ,
        let D := mfderiv II 𝓘(ℝ, Fin m → ℂ) ρ q
        ∀ u v, Θ q ![u, J q v] = H (D u) (D v)

/-- Restrict the same projected neighborhood to each active axis.
No vanishing family along an axis is part of the center data. -/
def nativeDiscProjBranchContract (Θ : Form E M 2) : Prop :=
  ∀ {N X : Scheme.{0}} [IsIntegral X] (p : N ⟶ X) {l : ℕ} (x : Fin l → X.functionField),
    (∃ k, x k = 1) →
    (∀ (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U] [IsNoetherianRing Γ(X, U)]
      [IsIntegrallyClosed Γ(X, U)] [Algebra ℂ Γ(X, U)] (e : Γ(X, U) →ₐ[ℂ] ℂ),
      (¬ ∃ O : X.Opens, hU.fromSpec ⟨RingHom.ker e, RingHom.ker_isPrime e⟩ ∈ O ∧
        IsIso (p ∣_ O)) →
      ∀ a ∈ nativeDiscDenominators Γ(X, U) x, ∀ j, ∀ b : Γ(X, U),
        algebraMap Γ(X, U) X.functionField b = a • x j → e b = 0) →
    ∀ (Ω : TopologicalSpace.Opens M) {ι : Type*} [Fintype ι] (r : M → ι → ℝ),
      (∀ q, q ∈ Ω ↔ 0 < ∏ i, r q i) →
      ∀ (n : ℕ) (c : M), nativeDiscProjectedCenter p Ω r Θ n c → nativeDiscAffineChart r Θ n c

omit [FiniteDimensional ℂ E] in
/-- Each active axis stays in the missing locus locally because
its own original component factor vanishes there. Restrict the
same projection and use the same row on all of these axes. -/
theorem native_disc_proj_branch (Θ : Form E M 2) : nativeDiscProjBranchContract Θ := by
  intro N X _ p l x hx hv Ω ι _ r ho n c hc
  obtain ⟨⟨χ, hp, hz, hd, hf, I, j, hj, hu⟩, U, hU, hne, hno, hic, ha,
    m, z, e, ρ, hdim, hρ⟩ := hc
  have := functionField_isFractionRing_of_isAffineOpen X U hU
  have ht : (0 : Model (n + 2)) ∈ χ.target := hz ▸ χ.map_source hp
  have h0 : χ.symm 0 = c := by rw [← hz, χ.left_inv hp]
  rw [← h0] at hρ
  have hnear := (χ.continuousAt_symm ht).eventually hρ
  refine ⟨χ, hp, hz, hd, hf, I, j, hj, hu, ?_⟩
  intro i hi
  obtain ⟨u, _, he⟩ := hu.2 i hi
  have hs : Tendsto (swapCoord n (j i)) (𝓝 0) (𝓝 0) := by
    simpa using (swapCoord n (j i)).continuous.tendsto 0
  filter_upwards [hs.eventually (hnear.and he).eventually_nhds] with t hgood
  intro y hy
  subst t
  let T := nativeDiscBranchAxis (j i)
  have hty := T.continuous.continuousAt (x := y)
  have hloc := hty.eventually hgood
  obtain ⟨⟨hsm, _, _, H, hH⟩, _⟩ := hloc.self_of_nhds
  refine ⟨Γ(X, U), X.functionField, inferInstance, inferInstance, inferInstance,
    inferInstance, hno, hic, inferInstance, ha, l, m, x, z, fun w => e (χ.symm (T w)),
    ρ, H, hx, hdim, hsm, hloc.mono fun _ h => h.1.2.1, ?_, hH⟩
  intro a hmem k b hb
  filter_upwards [hloc] with w hw
  apply hv U hU (e (χ.symm (T w))) _ a hmem k b hb
  apply hw.1.2.2.1
  have hw0 : r (χ.symm (T w)) i = 0 := by
    rw [hw.2.2]
    change u _ * ‖coord n (j i) (swapCoord n (j i) (tangentInclusion n w))‖ ^ 2 = 0
    simp
  rw [ho, Finset.prod_eq_zero (Finset.mem_univ i) hw0]
  exact lt_irrefl _

end DifferentialGeometry.PDE.RicciFlow
end
