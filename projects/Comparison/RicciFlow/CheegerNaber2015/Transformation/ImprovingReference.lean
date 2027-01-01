/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.PrefixMixed
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.Operator.LocalHarmonicCombination
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.RicciLimit.ComponentSplittingPrefixFamily

/-!
# Choosing the reference coordinates for the improving prefix

A positive triangular reference change on the prefix extends to the full map
while fixing its last coordinate. Its splitting tolerance can be prescribed
uniformly before choosing the expanding sequence.
-/

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal ProbabilityTheory Matrix Matrix.Norms.Operator

namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
universe u

private theorem exists_pos_prefix_extension_tolerance (k : ℕ) (K : ℝ)
    (hK : 0 ≤ K) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ ε ∧ η ≤ 1 ∧ (k : ℝ) * η ≤ 1 / 2 ∧
      (1 + K) * η ≤ 1 ∧ 32 * ((k : ℝ) + 2) * (1 + K) * η ≤ ε := by
  let L := 32 * ((k : ℝ) + 2) * (1 + K)
  have hL : 0 < L := by dsimp [L]; positivity
  let η := min (min ε 1) (min (1 / (2 * ((k : ℝ) + 1))) (min (1 / (1 + K)) (ε / L)))
  have hη : 0 < η := by dsimp [η]; positivity
  have hhead := (min_le_left _ _ : η ≤ min ε 1)
  have htail := (min_le_right _ _ : η ≤ _)
  have hk := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * ((k : ℝ) + 1))).mp
    (htail.trans (min_le_left _ _))
  have hmid := htail.trans (min_le_right _ _)
  have hK' := (le_div_iff₀ (by positivity : 0 < 1 + K)).mp (hmid.trans (min_le_left _ _))
  have hL' := (le_div_iff₀ hL).mp (hmid.trans (min_le_right _ _))
  refine ⟨η, hη, hhead.trans (min_le_left _ _), hhead.trans (min_le_right _ _), ?_, ?_, ?_⟩
  · nlinarith
  · linarith
  · change L * η ≤ ε
    rw [mul_comm]
    exact hL'

variable {M : ℕ → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
  [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]
  {g : ∀ i, SmoothRiemannianMetric I (M i)} {o : ∀ i, M i} {scale : ℕ → ℝ} {k : ℕ} {η : ℝ}

/-- The radii of the expanding half harmonicity balls tend to infinity. -/
theorem IsExpandingSplittingFamily.tendsto_cap {v : ∀ i, Fin k → M i → ℝ}
    {B : ℕ → ℝ → Matrix (Fin k) (Fin k) ℝ} (h : IsExpandingSplittingFamily g o scale v B η) :
    Tendsto (fun i => 1 / (2 * scale i)) atTop atTop := by
  apply tendsto_atTop.2
  intro R
  filter_upwards [h.tendsto_harmonicity_radius.eventually (eventually_ge_atTop (2 * R))] with i hi
  have he : 1 / (2 * scale i) = (scale i)⁻¹ / 2 := by field_simp
  rw [he]
  linarith

omit [I.Boundaryless] in
/-- Eventual equality of the actual coordinate functions preserves their improving splittings. -/
theorem HasImprovingReferenceSplittings.congr
    {u v : ∀ i, Fin k → M i → ℝ} (h : HasImprovingReferenceSplittings g o u)
    (he : ∀ᶠ i in atTop, u i = v i) : HasImprovingReferenceSplittings g o v where
  reference := by
    obtain ⟨δ, hd, hr⟩ := h.reference
    exact ⟨δ, hd, (hr.and he).mono fun _ hi => hi.2 ▸ hi.1⟩
  normalized := by
    intro R hR
    obtain ⟨δ, hd, hn⟩ := h.normalized R hR
    exact ⟨δ, hd, (hn.and he).mono fun _ hi => hi.2 ▸ hi.1⟩

/-- A prefix already in improving coordinates at radius two extends to a new positive
triangular reference normalization of the full expanding family. The initial maps need
only admit the improving prefix after the specified positive triangular changes. -/
theorem exists_pos_expanding_reference_with_improving_prefix (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ ε ∧ η ≤ 1 ∧
    ∀ {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
      [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]
      {g : ∀ i, SmoothRiemannianMetric I (M i)} {o : ∀ i, M i} {scale : ℕ → ℝ}
      {v : ∀ i, Fin (k + 1) → M i → ℝ} {B : ℕ → ℝ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ},
      IsExpandingSplittingFamily g o scale v B η → ∀ C : ℕ → Matrix (Fin k) (Fin k) ℝ,
      (∀ᶠ i in atTop, (C i).IsLowerTriangular ∧ ∀ a, 0 < C i a a) →
      HasImprovingReferenceSplittings g o (fun i a y => ∑ b, C i a b * v i b.castSucc y) →
      ∃ (D : ℕ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
        (B' : ℕ → ℝ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ),
        (∀ i, (D i).IsLowerTriangular ∧ ∀ a, 0 < D i a a) ∧
        let w := fun i a y => ∑ b, D i a b * v i b y
        IsExpandingSplittingFamily g o scale w B' ε ∧
        HasImprovingReferenceSplittings g o (fun i (a : Fin k) => w i a.castSucc) := by
  let K := 8 * (k : ℝ) ^ 3 * (1 + (2 * (k : ℝ) + 1) * (4 * (k : ℝ) + 2) ^ k)
  obtain ⟨η, hη, hηε, hη1, hk, hsize, hsmall⟩ := exists_pos_prefix_extension_tolerance
    k K (by dsimp [K]; positivity) hε
  refine ⟨η, hη, hηε, hη1, ?_⟩
  intro M _ _ _ _ _ g o scale v B h C hC hp
  let cap := fun i => 1 / (2 * scale i)
  have hfull : ∀ᶠ i in atTop, IsComponentSplittingOnBall (g i) (v i) (o i) 2 η ∧
      ∀ R ∈ Icc (2 : ℝ) (cap i), ∃ A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ,
        A.IsLowerTriangular ∧ (∀ a, 0 < A a a) ∧ IsComponentSplittingOnBall (g i)
          (fun a y => ∑ b, A a b * v i b y) (o i) R η := by
    filter_upwards [h.tendsto_cap.eventually (eventually_ge_atTop (2 : ℝ)),
      h.splitting] with i hc hi
    have h2 := (hi 2 ⟨le_rfl, hc⟩).2.2
    refine ⟨?_, fun R hR => ⟨B i R, hi R hR⟩⟩
    simpa [h.reference i, Matrix.one_apply] using h2
  obtain ⟨δ, hd, href⟩ := hp.reference
  have hprefix : ∀ᶠ i in atTop, (C i).IsLowerTriangular ∧ (∀ a, 0 < C i a a) ∧
      IsComponentSplittingOnBall (g i) (fun a y => ∑ b, C i a b * v i b.castSucc y) (o i) 2 η := by
    filter_upwards [hC, href, hd.eventually_lt_const hη] with i hi hr hl
    exact ⟨hi.1, hi.2, hr.mono hl.le⟩
  obtain ⟨D, B', hD, hfamily⟩ := exists_componentSplitting_prefix_reference_families
    M g o v cap hfull C hprefix hk hsize
  let w := fun i a y => ∑ b, D i a b * v i b y
  refine ⟨D, B', fun i => ⟨(hD i).1, (hD i).2.1⟩, ?_, ?_⟩
  · have hcomb i (a : Fin (k + 1)) := contMDiffOn_harmonic_combination (g i) (v i)
      (isOpen_lt (continuous_riemannianEDist _ _) continuous_const)
      (h.smooth i) (h.harmonic i) (D i a)
    exact ⟨h.complete, h.scale_pos, h.scale_zero, h.ricci, fun i a => (hcomb i a).1,
      fun i a => (hcomb i a).2, fun i => (hD i).2.2, by
        filter_upwards [hfamily] with i hi R hR
        obtain ⟨ht, hpos, hsplit⟩ := hi.2.2.2 R hR
        exact ⟨ht, hpos, hsplit.mono hsmall⟩⟩
  · apply hp.congr
    filter_upwards [hfamily] with i hi
    funext a y
    have hact := congrFun (hi.2.1 (fun b => v i b y)) a.castSucc
    simpa only [Fin.snoc_castSucc, Matrix.mulVec, dotProduct, Function.comp_apply] using hact.symm

end DifferentialGeometry
