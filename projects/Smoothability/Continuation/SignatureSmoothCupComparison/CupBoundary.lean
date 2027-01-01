import Continuation.SignatureSmoothCupComparison.CochainRestriction

/-! The signed Leibniz identity for arbitrary smooth cochains. -/

noncomputable section
open Manifold CategoryTheory
open scoped Manifold ContDiff Simplicial
namespace IndexTheory.DeRham

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **Leibniz rule** for the cup product: `δ (f ∪ g) = δ f ∪ g + (-1)^p f ∪ δ g`. -/
theorem smoothCoboundary_cupTo (p q N : ℕ) (hN : p + q = N) (f : SmoothCochain I M p)
    (g : SmoothCochain I M q) :
    smoothCoboundary N (cupTo N hN f g) =
      cupTo (N + 1) (by omega) (smoothCoboundary p f) g +
        (-1 : ℝ) ^ p • cupTo (N + 1) (by omega) f (smoothCoboundary q g) := by
  obtain ⟨F, rfl⟩ := singularToSmoothCochain_surjective (I := I) (M := M) p f
  obtain ⟨G, rfl⟩ := singularToSmoothCochain_surjective (I := I) (M := M) q g
  rw [cupTo_singularToSmoothCochain, smoothCoboundary_singularToSmoothCochain,
    ssetCoboundary_ssetCupTo p q N hN, map_add, map_smul,
    smoothCoboundary_singularToSmoothCochain, smoothCoboundary_singularToSmoothCochain,
    cupTo_singularToSmoothCochain, cupTo_singularToSmoothCochain]

theorem cupTo_cocycle (p q N : ℕ) (hN : p + q = N) (f : SmoothCochain I M p)
    (g : SmoothCochain I M q) (hf : smoothCoboundary p f = 0) (hg : smoothCoboundary q g = 0) :
    smoothCoboundary N (cupTo N hN f g) = 0 := by
  rw [smoothCoboundary_cupTo p q N hN, hf, hg]
  simp

theorem cupTo_coboundary_left (p q N : ℕ) (hN : p + q = N) (h : SmoothCochain I M p)
    (g : SmoothCochain I M q) (hg : smoothCoboundary q g = 0) :
    cupTo (N + 1) (by omega) (smoothCoboundary p h) g = smoothCoboundary N (cupTo N hN h g) := by
  rw [smoothCoboundary_cupTo p q N hN, hg]
  simp

theorem cupTo_coboundary_right (p q N : ℕ) (hN : p + q = N) (f : SmoothCochain I M p)
    (hf : smoothCoboundary p f = 0) (h : SmoothCochain I M q) :
    cupTo (N + 1) (by omega) f (smoothCoboundary q h) =
      (-1 : ℝ) ^ p • smoothCoboundary N (cupTo N hN f h) := by
  rw [smoothCoboundary_cupTo p q N hN, hf, map_zero, LinearMap.zero_apply, zero_add, smul_smul,
    ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]

end IndexTheory.DeRham
