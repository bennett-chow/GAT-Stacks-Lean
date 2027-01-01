/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Matrix.PolarBounds
import RicciFlow.Analysis.Matrix.OrthogonalProcrustes
/-! # The weighted orthogonal polar center

For finitely many real matrices with nonnegative weights summing to one, a
Frobenius cluster of radius `δ < 1` around an orthogonal anchor has invertible
weighted mean. Its canonical polar factor is orthogonal and lies within `2 * δ`
of the anchor. When all samples are orthogonal, every singular value of the mean
lies in `[1 - δ, 1]`, and the center uniquely minimizes the weighted chordal energy
on the entire orthogonal group, with quadratic gap `(1 - δ) / 2`.

Weights may vanish, and no orientation or nonempty matrix-index assumption is
imposed. The definition also makes sense for unnormalized or signed weights;
its unconditional equivariance and reindexing statements hold in that generality.
-/

open scoped MatrixOrder Matrix.Norms.L2Operator
namespace Matrix
variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]

/-- The finite weighted matrix mean; normalization is a hypothesis of its estimates. -/
def weightedMean (w : ι → ℝ) (B : ι → Matrix n n ℝ) : Matrix n n ℝ :=
  ∑ i, w i • B i

/-- The canonical polar correction of the weighted matrix mean, totalized at singular means. -/
noncomputable def weightedPolarCenter (w : ι → ℝ) (B : ι → Matrix n n ℝ) : Matrix n n ℝ :=
  polarFactor (weightedMean w B)

/-- Half the weighted sum of squared Frobenius distances to the samples. -/
noncomputable def orthogonalChordalEnergy (w : ι → ℝ) (B : ι → Matrix n n ℝ)
    (Z : Matrix n n ℝ) : ℝ := (1 / 2 : ℝ) * ∑ i, w i * frobeniusNorm (Z - B i) ^ 2

open scoped Matrix.Norms.Frobenius in
/-- A nonnegative normalized average stays in every Frobenius ball containing the samples. -/
lemma frobeniusNorm_weightedMean_sub_le (w : ι → ℝ) (B : ι → Matrix n n ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (R : Matrix n n ℝ) {δ : ℝ}
    (hnear : ∀ i, frobeniusNorm (B i - R) ≤ δ) :
    frobeniusNorm (weightedMean w B - R) ≤ δ := by
  have heq : weightedMean w B - R = ∑ i, w i • (B i - R) := by
    simp only [weightedMean, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
      hs, one_smul]
  rw [heq]
  change ‖∑ i, w i • (B i - R)‖ ≤ δ
  calc
    _ ≤ ∑ i, ‖w i • (B i - R)‖ := norm_sum_le _ _
    _ = ∑ i, w i * frobeniusNorm (B i - R) := by
      simp only [norm_smul, Real.norm_of_nonneg (hw _), frobeniusNorm]
    _ ≤ ∑ i, w i * δ := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hnear i) (hw i)
    _ = δ := by rw [← Finset.sum_mul, hs, one_mul]

/-- A convex combination of orthogonal matrices is an operator contraction. -/
lemma l2_opNorm_weightedMean_le_one (w : ι → ℝ) (B : ι → Matrix n n ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hB : ∀ i, B i ∈ orthogonalGroup n ℝ) : ‖weightedMean w B‖ ≤ 1 := by
  calc
    _ ≤ ∑ i, ‖w i • B i‖ := norm_sum_le _ _
    _ = ∑ i, w i * ‖B i‖ := by simp only [norm_smul, Real.norm_of_nonneg (hw _)]
    _ ≤ ∑ i, w i * 1 := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (l2_opNorm_le_one_of_mem_orthogonalGroup (hB i)) (hw i)
    _ = 1 := by simpa only [mul_one] using hs

/-- A weighted cluster of radius less than one about an orthogonal anchor has invertible mean. -/
lemma isUnit_weightedMean_of_cluster (w : ι → ℝ) (B : ι → Matrix n n ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    {R : Matrix n n ℝ} (hR : R ∈ orthogonalGroup n ℝ) {δ : ℝ} (hδ : δ < 1)
    (hnear : ∀ i, frobeniusNorm (B i - R) ≤ δ) : IsUnit (weightedMean w B) := by
  apply isUnit_of_l2_opNorm_sub_orthogonal_lt_one hR
  exact ((l2_opNorm_le_frobeniusNorm _).trans
    (frobeniusNorm_weightedMean_sub_le w B hw hs R hnear)).trans_lt hδ

/-- The canonical center of a sufficiently small cluster is orthogonal. -/
lemma weightedPolarCenter_mem_orthogonalGroup (w : ι → ℝ) (B : ι → Matrix n n ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    {R : Matrix n n ℝ} (hR : R ∈ orthogonalGroup n ℝ) {δ : ℝ} (hδ : δ < 1)
    (hnear : ∀ i, frobeniusNorm (B i - R) ≤ δ) :
    weightedPolarCenter w B ∈ orthogonalGroup n ℝ :=
  polarFactor_mem_orthogonalGroup (isUnit_weightedMean_of_cluster w B hw hs hR hδ hnear)

/-- All singular values of a clustered orthogonal weighted mean lie between `1 - δ` and `1`. -/
lemma weightedMean_singularValue_bounds (w : ι → ℝ) (B : ι → Matrix n n ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hB : ∀ i, B i ∈ orthogonalGroup n ℝ)
    {R : Matrix n n ℝ} (hR : R ∈ orthogonalGroup n ℝ) {δ : ℝ} (hδ : δ < 1)
    (hnear : ∀ i, frobeniusNorm (B i - R) ≤ δ) :
    (1 - δ) • (1 : Matrix n n ℝ) ≤ CFC.sqrt ((weightedMean w B)ᴴ * weightedMean w B) ∧
      CFC.sqrt ((weightedMean w B)ᴴ * weightedMean w B) ≤ (1 : Matrix n n ℝ) := by
  have hM := isUnit_weightedMean_of_cluster w B hw hs hR hδ hnear
  exact ⟨smul_one_le_sqrt_gram_of_near_orthogonal hM hR
    ((l2_opNorm_le_frobeniusNorm _).trans (frobeniusNorm_weightedMean_sub_le w B hw hs R hnear)),
    sqrt_gram_le_one_of_l2_opNorm_le_one hM (l2_opNorm_weightedMean_le_one w B hw hs hB)⟩

/-- On the orthogonal group, the energy is dimension minus the trace pairing with the mean. -/
lemma orthogonalChordalEnergy_eq_trace (w : ι → ℝ) (B : ι → Matrix n n ℝ) (hw : ∑ i, w i = 1)
    (hB : ∀ i, B i ∈ orthogonalGroup n ℝ) {Z : Matrix n n ℝ}
    (hZ : Z ∈ orthogonalGroup n ℝ) :
    orthogonalChordalEnergy w B Z = Fintype.card n - (Zᵀ * weightedMean w B).trace := by
  have hn (W : Matrix n n ℝ) (hW : W ∈ orthogonalGroup n ℝ) :
      frobeniusNorm W ^ 2 = Fintype.card n := by
    rw [frobeniusNorm_sq_eq_trace, (mem_orthogonalGroup_iff' n ℝ).mp hW, trace_one]
  simp only [orthogonalChordalEnergy, frobeniusNorm_sub_sq, hn Z hZ, hn _ (hB _),
    weightedMean, Matrix.mul_sum, trace_sum, Matrix.mul_smul, trace_smul, smul_eq_mul]
  rw [show (∑ i, w i * ((Fintype.card n : ℝ) + Fintype.card n -
      2 * (Zᵀ * B i).trace)) =
      2 * Fintype.card n * (∑ i, w i) - 2 * ∑ i, w i * (Zᵀ * B i).trace by
    calc
      _ = ∑ i, (2 * Fintype.card n * w i - 2 * (w i * (Zᵀ * B i).trace)) := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]]
  rw [hw]
  ring


/-- The actual weighted energy has a uniform quadratic gap above the canonical center. -/
lemma weightedPolarCenter_energy_gap (w : ι → ℝ) (B : ι → Matrix n n ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hB : ∀ i, B i ∈ orthogonalGroup n ℝ)
    {R : Matrix n n ℝ} (hR : R ∈ orthogonalGroup n ℝ) {δ : ℝ} (hδ : δ < 1)
    (hnear : ∀ i, frobeniusNorm (B i - R) ≤ δ) {Z : Matrix n n ℝ}
    (hZ : Z ∈ orthogonalGroup n ℝ) :
    ((1 - δ) / 2) * frobeniusNorm (Z - weightedPolarCenter w B) ^ 2 ≤
      orthogonalChordalEnergy w B Z - orthogonalChordalEnergy w B (weightedPolarCenter w B) := by
  have hM := isUnit_weightedMean_of_cluster w B hw hs hR hδ hnear
  have hg := polarFactor_trace_gap hM hZ
    (weightedMean_singularValue_bounds w B hw hs hB hR hδ hnear).1
  rw [orthogonalChordalEnergy_eq_trace w B hs hB hZ,
    orthogonalChordalEnergy_eq_trace w B hs hB
      (weightedPolarCenter_mem_orthogonalGroup w B hw hs hR hδ hnear)]
  dsimp only [weightedPolarCenter]
  linarith

/-- The canonical center globally minimizes weighted chordal energy on the orthogonal group. -/
lemma weightedPolarCenter_isMinOn (w : ι → ℝ) (B : ι → Matrix n n ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hB : ∀ i, B i ∈ orthogonalGroup n ℝ)
    {R : Matrix n n ℝ} (hR : R ∈ orthogonalGroup n ℝ) {δ : ℝ} (hδ : δ < 1)
    (hnear : ∀ i, frobeniusNorm (B i - R) ≤ δ) :
    IsMinOn (orthogonalChordalEnergy w B) (orthogonalGroup n ℝ) (weightedPolarCenter w B) := by
  intro Z hZ
  change orthogonalChordalEnergy w B (weightedPolarCenter w B) ≤ orthogonalChordalEnergy w B Z
  have h := weightedPolarCenter_energy_gap w B hw hs hB hR hδ hnear hZ
  have hp : 0 ≤ ((1 - δ) / 2) * frobeniusNorm (Z - weightedPolarCenter w B) ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  linarith

open scoped Matrix.Norms.Frobenius in
/-- Any orthogonal competitor with energy at most that of the center equals the center. -/
lemma eq_weightedPolarCenter_of_energy_le (w : ι → ℝ) (B : ι → Matrix n n ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hB : ∀ i, B i ∈ orthogonalGroup n ℝ)
    {R : Matrix n n ℝ} (hR : R ∈ orthogonalGroup n ℝ) {δ : ℝ} (hδ : δ < 1)
    (hnear : ∀ i, frobeniusNorm (B i - R) ≤ δ) {Z : Matrix n n ℝ}
    (hZ : Z ∈ orthogonalGroup n ℝ)
    (henergy : orthogonalChordalEnergy w B Z ≤
      orthogonalChordalEnergy w B (weightedPolarCenter w B)) : Z = weightedPolarCenter w B := by
  have h := weightedPolarCenter_energy_gap w B hw hs hB hR hδ hnear hZ
  have hp : 0 < (1 - δ) / 2 := by linarith
  have hz : frobeniusNorm (Z - weightedPolarCenter w B) ^ 2 = 0 := by
    nlinarith only [h, henergy, hp, sq_nonneg (frobeniusNorm (Z - weightedPolarCenter w B))]
  have hn : frobeniusNorm (Z - weightedPolarCenter w B) = 0 := (sq_eq_zero_iff).mp hz
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)

/-- The center lies within twice the cluster radius of the chosen orthogonal anchor. -/
lemma frobeniusNorm_weightedPolarCenter_sub_le (w : ι → ℝ) (B : ι → Matrix n n ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    {R : Matrix n n ℝ} (hR : R ∈ orthogonalGroup n ℝ) {δ : ℝ} (hδ : δ < 1)
    (hnear : ∀ i, frobeniusNorm (B i - R) ≤ δ) :
    frobeniusNorm (weightedPolarCenter w B - R) ≤ 2 * δ := by
  exact (frobeniusNorm_polarFactor_sub_orthogonal_le
    (isUnit_weightedMean_of_cluster w B hw hs hR hδ hnear) hR).trans
      (mul_le_mul_of_nonneg_left (frobeniusNorm_weightedMean_sub_le w B hw hs R hnear)
        (by norm_num))

/-- A clustered family has exactly one global orthogonal energy minimizer. -/
lemma existsUnique_orthogonalChordalEnergy_minimizer
    (w : ι → ℝ) (B : ι → Matrix n n ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hB : ∀ i, B i ∈ orthogonalGroup n ℝ)
    {R : Matrix n n ℝ} (hR : R ∈ orthogonalGroup n ℝ) {δ : ℝ} (hδ : δ < 1)
    (hnear : ∀ i, frobeniusNorm (B i - R) ≤ δ) :
    ∃! Z, Z ∈ orthogonalGroup n ℝ ∧
      IsMinOn (orthogonalChordalEnergy w B) (orthogonalGroup n ℝ) Z := by
  refine ⟨weightedPolarCenter w B, ⟨weightedPolarCenter_mem_orthogonalGroup w B hw hs hR hδ hnear,
    weightedPolarCenter_isMinOn w B hw hs hB hR hδ hnear⟩, ?_⟩
  intro Z hZ
  exact eq_weightedPolarCenter_of_energy_le w B hw hs hB hR hδ hnear hZ.1
    (hZ.2 (weightedPolarCenter_mem_orthogonalGroup w B hw hs hR hδ hnear))

/-- The center respects both orthogonal actions, including orientation-reversing actions. -/
lemma weightedPolarCenter_orthogonal_mul_mul_orthogonal
    (w : ι → ℝ) (B : ι → Matrix n n ℝ) {L R : Matrix n n ℝ}
    (hL : L ∈ orthogonalGroup n ℝ) (hR : R ∈ orthogonalGroup n ℝ) :
    weightedPolarCenter w (fun i => L * B i * R) = L * weightedPolarCenter w B * R := by
  unfold weightedPolarCenter weightedMean
  rw [show (∑ i, w i • (L * B i * R)) = L * (∑ i, w i • B i) * R by
    simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.mul_smul, Matrix.smul_mul]]
  exact polarFactor_orthogonal_mul_mul_orthogonal _ hL hR

/-- The center is independent of the enumeration of its weighted samples. -/
lemma weightedPolarCenter_reindex {κ : Type*} [Fintype κ] (e : κ ≃ ι)
    (w : ι → ℝ) (B : ι → Matrix n n ℝ) :
    weightedPolarCenter (w ∘ e) (B ∘ e) = weightedPolarCenter w B := by
  unfold weightedPolarCenter weightedMean
  congr 1
  exact e.sum_comp (fun i => w i • B i)
end Matrix
