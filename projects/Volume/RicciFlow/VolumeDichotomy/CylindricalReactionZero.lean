import RicciFlow.VolumeDichotomy.RankOneCylinderAxes
import Mathlib.Analysis.Matrix.PosDef

/-! # The nonnegative cylindrical reaction defect -/
noncomputable section
open Matrix Unitary
namespace RicciFlow.VolumeDichotomy

private theorem trace_square_spectral {A : Matrix (Fin 3) (Fin 3) ℝ}
    (h : A.IsHermitian) : (A * A).trace = ∑ i, h.eigenvalues i ^ 2 := by
  let D : Matrix (Fin 3) (Fin 3) ℝ := diagonal h.eigenvalues
  have hs : A = conjStarAlgAut ℝ _ h.eigenvectorUnitary D := h.spectral_theorem
  conv_lhs => rw [hs, ← map_mul]
  simp [conjStarAlgAut_apply, trace_mul_cycle, D, diagonal_mul_diagonal, sq]

/-- The quadratic reaction defect is nonnegative for every positive semidefinite
three-dimensional operator. -/
theorem cylindricalReaction_nonneg {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.PosSemidef) : 0 ≤ A.trace ^ 2 - (A * A).trace := by
  rw [hA.isHermitian.trace_eq_sum_eigenvalues, trace_square_spectral hA.isHermitian]
  simp only [Fin.sum_univ_three, RCLike.ofReal_real_eq_id, id_eq]
  have h01 := mul_nonneg (hA.eigenvalues_nonneg 0) (hA.eigenvalues_nonneg 1)
  have h02 := mul_nonneg (hA.eigenvalues_nonneg 0) (hA.eigenvalues_nonneg 2)
  have h12 := mul_nonneg (hA.eigenvalues_nonneg 1) (hA.eigenvalues_nonneg 2)
  nlinarith

/-- At the scalar-one normalization, vanishing reaction is exactly rank one. -/
theorem cylindricalReaction_eq_zero_iff_rank_one {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.PosSemidef) (ht : A.trace = 1 / 2) :
    A.trace ^ 2 - (A * A).trace = 0 ↔ A.rank = 1 := by
  let e := hA.isHermitian.eigenvalues
  have htrace : e 0 + e 1 + e 2 = 1 / 2 := by
    simpa [e, Fin.sum_univ_three] using (hA.isHermitian.trace_eq_sum_eigenvalues.symm.trans ht)
  have hform : A.trace ^ 2 - (A * A).trace =
      2 * (e 0 * e 1 + e 0 * e 2 + e 1 * e 2) := by
    rw [hA.isHermitian.trace_eq_sum_eigenvalues, trace_square_spectral hA.isHermitian]
    simp only [Fin.sum_univ_three, RCLike.ofReal_real_eq_id, id_eq]
    dsimp [e]
    ring
  have hp (i : Fin 3) : 0 ≤ e i := hA.eigenvalues_nonneg i
  rw [hA.isHermitian.rank_eq_card_non_zero_eigs]
  constructor
  · intro hz
    have hp01 : e 0 * e 1 = 0 := by
      rw [hform] at hz
      nlinarith [mul_nonneg (hp 0) (hp 1), mul_nonneg (hp 0) (hp 2),
        mul_nonneg (hp 1) (hp 2)]
    have hp02 : e 0 * e 2 = 0 := by
      rw [hform] at hz
      nlinarith [mul_nonneg (hp 0) (hp 1), mul_nonneg (hp 0) (hp 2),
        mul_nonneg (hp 1) (hp 2)]
    have hp12 : e 1 * e 2 = 0 := by
      rw [hform] at hz
      nlinarith [mul_nonneg (hp 0) (hp 1), mul_nonneg (hp 0) (hp 2),
        mul_nonneg (hp 1) (hp 2)]
    have hpair (i j : Fin 3) (hij : i ≠ j) : e i * e j = 0 := by
      fin_cases i <;> fin_cases j
      all_goals first
      | exact (hij rfl).elim
      | exact hp01
      | exact hp02
      | exact hp12
      | exact (mul_comm _ _).trans hp01
      | exact (mul_comm _ _).trans hp02
      | exact (mul_comm _ _).trans hp12
    obtain ⟨i, hi⟩ : ∃ i, e i ≠ 0 := by
      by_contra h
      push Not at h
      simp [h] at htrace
    apply Fintype.card_eq_one_iff.mpr
    refine ⟨⟨i, hi⟩, fun j => ?_⟩
    apply Subtype.ext
    by_contra hji
    exact hi ((mul_eq_zero.mp (hpair i j.val (Ne.symm hji))).resolve_right j.property)
  · intro hr
    obtain ⟨i, hi⟩ := Fintype.card_eq_one_iff.mp hr
    have hpair (j k : Fin 3) (hjk : j ≠ k) : e j * e k = 0 := by
      by_cases hj : e j = 0
      · simp [hj]
      by_cases hk : e k = 0
      · simp [hk]
      have hj' := congrArg Subtype.val (hi ⟨j, hj⟩)
      have hk' := congrArg Subtype.val (hi ⟨k, hk⟩)
      exact False.elim (hjk (hj'.trans hk'.symm))
    rw [hform, hpair 0 1 (by decide), hpair 0 2 (by decide), hpair 1 2 (by decide)]
    norm_num

/-- Zero reaction therefore identifies a normalized cylinder axis. -/
theorem mem_normalizedCylinderSectionalMatrices_of_reaction_zero
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.PosSemidef) (ht : A.trace = 1 / 2)
    (hz : A.trace ^ 2 - (A * A).trace = 0) :
    A ∈ normalizedCylinderSectionalMatrices :=
  mem_normalizedCylinderSectionalMatrices_of_rank_one hA
    ((cylindricalReaction_eq_zero_iff_rank_one hA ht).mp hz) ht

open Set Filter Bundle Manifold MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Convex DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff _root_.Topology
universe u v
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩


/-- The actual zero-AVR limits have nonnegative reaction, and its zero set is rank one. -/
theorem horizontalSectionalLimit_cylindricalReaction
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ y, IsMarkovKernel (κ y)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun y t => κ y t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun y t => κ y t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ η : ℝ, 0 < η ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) η)
    {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : B ∈ horizontalSectionalLimits g f)
 :
    0 ≤ B.trace ^ 2 - (B * B).trace ∧
      (B.trace ^ 2 - (B * B).trace = 0 ↔ B.rank = 1) := by
  obtain ⟨ht, hpos⟩ := horizontalSectionalLimit_trace_and_posSemidef hn hdim hzero κ
    hcompare hreg hexclude hvol hB
  exact ⟨cylindricalReaction_nonneg hpos, cylindricalReaction_eq_zero_iff_rank_one hpos ht⟩

end RicciFlow.VolumeDichotomy
