module

public import GenericTypeI.Defs.PendingBamEntropy
public import GenericTypeI.Entropy.BamCor37Close
public import GenericTypeI.Entropy.BamCor38
public import GenericTypeI.Entropy.ForwardHeatGalerkin
public import DGExt.Analysis.Measure.Wasserstein.HnCenter

/-!
# Black box 9: Bamler's entropy and heat-kernel bounds

Black-box axioms for R. H. Bamler, *Entropy and heat kernel bounds on a Ricci flow
background*, arXiv:2008.07093v3 (`sources/BamEntropy/src-2008.07093v3/HK08-arxiv-3.tex`), promoted
from `GenericTypeI/Pending/` under Author Decision 2026-11-25.  Lemma 2.7 (`bamEntropy_lem2_7`,
proved in `GenericTypeI/Entropy/ForwardHeatGalerkin.lean`), Corollary 3.7 (`bamEntropy_cor3_7`,
proved unconditionally in `GenericTypeI/Entropy/BamCor37Close.lean`), Corollary 3.8
(`bamEntropy_cor3_8`, proved from `bamEntropy_cor3_7` in `GenericTypeI/Entropy/BamCor38.lean`),
Proposition 3.12 (`bamEntropy_prop3_12`, proved from `bamEntropy_cor3_8` via
`DGExt/Analysis/Measure/Wasserstein/HnCenter.lean`), and Theorem 10.2 (`bamEntropy_thm10_2`, proved
from `bamEntropy_thm10_3`) are all proved theorems; only `bamEntropy_prop5_2`, `bamEntropy_thm7_1`,
`bamEntropy_thm7_2`, and `bamEntropy_thm10_3` are axioms.  Theorem 10.3 is axiomatized on the
reconciled domain `0 < ε ≤ 1` (see the docstring of `bamEntropy_thm10_3`), not on the literal
`∀ ε > 0` quantifier of `HK08-arxiv-3.tex:2214`.
-/

@[expose] public section

set_option autoImplicit false

namespace GenericTypeI.Blackbox

open GenericTypeI.PendingPreview
open DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow
open scoped ContDiff

universe u uE uH

section FixedManifold

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I (⊤ : ℕ∞) M] [IsManifold I 1 M]
variable [SigmaCompactSpace M] [T2Space M]
variable [CompactSpace M] [BoundarylessManifold I M] [ConnectedSpace M]

/-- Proved theorem (standard axioms only, in `GenericTypeI/Entropy/ForwardHeatGalerkin.lean`):
`W_1` monotonicity for conjugate heat flows (Ricci-flow specialisation).

Source: R. H. Bamler, arXiv:2008.07093v3, Lemma 2.7
(`HK08-arxiv-3.tex`, line 403, label `Lem_monotonicity_W1`). -/
theorem bamEntropy_lem2_7 :
    BamEntropyLem2_7Statement (E := E) (H := H) (I := I) (M := M) :=
  GenericTypeI.PendingPreview.bamEntropy_lem2_7_proved

/-- Proved theorem (standard axioms only, in `GenericTypeI/Entropy/BamCor37Close.lean`): variance
monotonicity `t ↦ Var_t(v₁ dg_t, v₂ dg_t) + H_n t` (Ricci-flow specialisation).

Source: R. H. Bamler, arXiv:2008.07093v3, Corollary 3.7
(`HK08-arxiv-3.tex`, line 506, label `Cor_conj_HK_monotone`). -/
theorem bamEntropy_cor3_7 :
    BamEntropyCor3_7Statement (E := E) (H := H) (I := I) (M := M) :=
  GenericTypeI.PendingPreview.bamEntropy_cor3_7_proved

/-- Proved theorem (from `bamEntropy_cor3_7`, in `GenericTypeI/Entropy/BamCor38.lean`): conjugate
heat-kernel variance bounds (Ricci-flow specialisation).

Source: R. H. Bamler, arXiv:2008.07093v3, Corollary 3.8
(`HK08-arxiv-3.tex`, line 516, label `Cor_HK_monotone_Hn`). -/
theorem bamEntropy_cor3_8 :
    BamEntropyCor3_8Statement (E := E) (H := H) (I := I) (M := M) :=
  GenericTypeI.PendingPreview.bamEntropy_cor3_8_of_cor3_7 bamEntropy_cor3_7

/-- Proved theorem (from `bamEntropy_cor3_8` via `DGExt/.../HnCenter.lean`):
existence and diameter bound for `H_n`-centers.

Source: R. H. Bamler, arXiv:2008.07093v3, Proposition 3.12
(`HK08-arxiv-3.tex`, line 538, label `Prop_exist_H-center`). -/
theorem bamEntropy_prop3_12_of_cor3_8
    (h38 : BamEntropyCor3_8Statement (E := E) (H := H) (I := I) (M := M)) :
    BamEntropyProp3_12Statement (E := E) (H := H) (I := I) (M := M) := by
  intro D hD S hS K hK hsm hpos hmass x₀ t₀ ht₀ t ht hle
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  let _ : MetricSpace M := DifferentialGeometry.inducedMetricSpace (I := I) (S.base.metric t)
  have hvar := (h38 D hD S hS K hK hsm hpos hmass x₀ x₀ t₀ ht₀ t ht hle).2
  constructor
  · exact DifferentialGeometry.exists_variance_dirac_le_of_varianceSelf_le
      (conjHeatKernelProba (I := I) S K hK hpos hmass x₀ t₀ t ht₀ ht hle)
      ENNReal.ofReal_ne_top hvar
  · intro z₁ z₂ hz₁ hz₂
    exact DifferentialGeometry.dist_le_two_sqrt_of_variance_dirac_le
      (conjHeatKernelProba (I := I) S K hK hpos hmass x₀ t₀ t ht₀ ht hle)
      z₁ z₂ (bamlerHn (Module.finrank ℝ E) * (t₀ - t)) hz₁ hz₂

/-- Proved `H_n`-center theorem (from `bamEntropy_cor3_8`). -/
theorem bamEntropy_prop3_12 :
    BamEntropyProp3_12Statement (E := E) (H := H) (I := I) (M := M) :=
  bamEntropy_prop3_12_of_cor3_8 bamEntropy_cor3_8

/-- Black box 9a: basic properties (continuity, derivative identities (5.3)–(5.6) at interior times,
and two-sided comparison (5.7)) of pointed Nash entropy.

Source: R. H. Bamler, arXiv:2008.07093v3, Proposition 5.2
(`HK08-arxiv-3.tex`, line 987, label `Prop_NN_basic_properties`). -/
axiom bamEntropy_prop5_2 :
    BamEntropyProp5_2Statement (E := E) (H := H) (I := I) (M := M)

end FixedManifold

/-- Black box 9b: `L∞` upper bound on the heat kernel with uniform dimensional constant `C₀(n)`.

Source: R. H. Bamler, arXiv:2008.07093v3, Theorem 7.1
(`HK08-arxiv-3.tex`, line 1297, label `Thm_HK_Linfty_bound`). -/
axiom bamEntropy_thm7_1 (n : ℕ) :
    BamEntropyThm7_1LinftyStatement.{uE, uH, u} n

/-- Black box 9c: pointwise and product Gaussian upper bounds on the heat kernel with uniform
dimensional constant `Cfun(n)`.

Source: R. H. Bamler, arXiv:2008.07093v3, Theorem 7.2
(`HK08-arxiv-3.tex`, line 1308, label `Thm_HK_pointwise_Gaussian`). -/
axiom bamEntropy_thm7_2 (n : ℕ) :
    BamEntropyThm7_2Statement.{uE, uH, u} n

/-- Black box 9d: strong `ε`-regularity theorem with uniform dimensional constant `δ(n, ε)` on
the reconciled domain `0 < ε ≤ 1`.

**Source-domain ambiguity (recorded).** The source states Theorem 10.3 for every `ε > 0`
(`HK08-arxiv-3.tex:2214`, inside the theorem environment at lines 2213–2219), but its own
definition of the conventional parabolic neighborhood
(`HK08-arxiv-3.tex:1846`, `eq_def_par_nbhd`) requires the backward time offset `T⁻ ≥ 0` and
uses `T⁻ = (1 - ε) r²` in the theorem. For `ε > 1` this is negative: the literal window becomes
the forward interval `[t + (ε-1)r², t + ε⁻¹r²]`, which is empty for `ε > (1 + √5)/2` and in
particular at `ε = 2` (formalized by `parabolicNeighborhood_thm10_3_empty_at_two` in
`GenericTypeI/Defs/PendingBamEntropy.lean`). The proof at `HK08-arxiv-3.tex:2301` instead
establishes the one-time bound on the backward window `[θ, 1]` (`θ > 0`), matching the
`N*_{t-r²}` evaluation of the statement. The maximal domain on which `T⁻ = (1-ε)r² ≥ 0`,
the backward-offset convention is unambiguous, and the `[θ,1]` proof applies is
`0 < ε ≤ 1`; both windows are then nonempty and contain the base point
(`parabolicNeighborhood_thm10_3_mem_self`). This reconciled domain is what is axiomatized
here, not the literal source quantifier. See the docstring of `BamEntropyThm10_3Statement`.

Source: R. H. Bamler, arXiv:2008.07093v3, Theorem 10.3
(`HK08-arxiv-3.tex`, lines 2213–2219, label `Thm_eps_regularity`), with the domain reconciled as
above against `HK08-arxiv-3.tex:1846` and the proof at `HK08-arxiv-3.tex:2301`. -/
axiom bamEntropy_thm10_3 (n : ℕ) :
    BamEntropyThm10_3Statement.{uE, uH, u} n

/-- Proved application of `bamEntropy_thm10_3` to `0 < ε < 1`, within the reconciled domain
`0 < ε ≤ 1` (where the backward parabolic window `-(1 - ε) r²` is nonpositive). -/
theorem bamEntropy_thm10_3_lt_one (n : ℕ) (ε : ℝ) (hε0 : 0 < ε) (_hε1 : ε < 1) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
        [FiniteDimensional Real E] [CompleteSpace E]
        {H : Type uH} [TopologicalSpace H]
        {I : ModelWithCorners Real E H}
        {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
        [IsManifold I ∞ M] [IsManifold I 1 M]
        [SigmaCompactSpace M] [T2Space M]
        [CompactSpace M] [BoundarylessManifold I M] [ConnectedSpace M],
        Module.finrank ℝ E = n →
      ∀ (D : RealTimeInterval), D.IsGenuine →
      ∀ (S : SolutionOn (I := I) (M := M) D), IsSolutionOn (I := I) S →
      ∀ (K : M → ℝ → M → ℝ → ℝ), ∀ (_hK : IsHeatKernel (I := I) S K),
      ∀ (_hsm : IsHeatKernelSmooth (I := I) D K),
      ∀ (_hpos : IsHeatKernelPositive D K), ∀ (_hmass : IsHeatKernelUnitMass (I := I) S K),
      ∀ (x : M), ∀ (t : ℝ), ∀ (_ht : t ∈ D.carrier),
      ∀ (r : ℝ), 0 < r →
        (∀ u : ℝ, t - r ^ 2 ≤ u → u ≤ t → u ∈ D.carrier) →
        -δ ≤ pointedNashEntropy (I := I) S K x t (r ^ 2) →
          (∀ q ∈ parabolicNeighborhood (I := I) S x t (ε⁻¹ * r) ((1 - ε) * r ^ 2)
              (ε⁻¹ * r ^ 2),
            rmNormAt (I := I) S q.2 q.1 ≤ ε * (r ^ 2)⁻¹) ∧
          (∀ q ∈ parabolicNeighborhood (I := I) S x t (ε⁻¹ * r) ((1 - ε) * r ^ 2) 0,
            -ε ≤ pointedNashEntropyStar (I := I) S K (t - r ^ 2) q.1 q.2) :=
  bamEntropy_thm10_3 n ε hε0 (le_of_lt _hε1)

/-- Proved theorem (from `BamEntropyThm10_3Statement`): simple `ε`-regularity theorem with uniform
dimensional constant `ε(n)`.

Source: R. H. Bamler, arXiv:2008.07093v3, Theorem 10.2
(`HK08-arxiv-3.tex`, line 2205, label `Thm_simple_eps_regularity`). -/
theorem bamEntropy_thm10_2_of_thm10_3 (n : ℕ)
    (h103 : BamEntropyThm10_3Statement.{uE, uH, u} n) :
    BamEntropyThm10_2SimpleStatement.{uE, uH, u} n := by
  obtain ⟨δ, hδ, hbody⟩ := h103 (1 / 2) (by norm_num) (by norm_num)
  refine ⟨min (1 / 2) δ, lt_min (by norm_num) hδ, ?_⟩
  intro E _ _ _ _ H _ I M _ _ _ _ _ _ _ _ _ hn D hD S hS K hK hsm hpos hmass x t ht r hr hdom hN
  set ε : ℝ := min (1 / 2) δ
  have hε_pos : 0 < ε := lt_min (by norm_num) hδ
  have hε_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_δ : ε ≤ δ := min_le_right _ _
  have hNδ : -δ ≤ DifferentialGeometry.RicciFlow.pointedNashEntropy (I := I) S K x t (r ^ 2) := by
    linarith
  have hrm := (hbody hn D hD S hS K hK hsm hpos hmass x t ht r hr hdom hNδ).1
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr
  have hεr_pos : 0 < ε * r := mul_pos hε_pos hr
  have hε2_le : ε ^ 2 ≤ 1 / 2 := by nlinarith
  have hmem : ∀ q ∈ parabolicNeighborhood (I := I) S x t (ε * r) ((ε * r) ^ 2) ((ε * r) ^ 2),
      rmNormAt (I := I) S q.2 q.1 ≤ ((ε * r) ^ 2)⁻¹ := by
    intro q hq
    have hq' : q ∈ parabolicNeighborhood (I := I) S x t
        ((1 / 2 : ℝ)⁻¹ * r) ((1 - (1 / 2 : ℝ)) * r ^ 2) ((1 / 2 : ℝ)⁻¹ * r ^ 2) := by
      refine ⟨hq.1, ?_, ?_, ?_⟩
      · have hsq : (ε * r) ^ 2 ≤ (1 - (1 / 2 : ℝ)) * r ^ 2 := by
          rw [mul_pow]; nlinarith
        linarith [hq.2.1]
      · have hsq : (ε * r) ^ 2 ≤ (1 / 2 : ℝ)⁻¹ * r ^ 2 := by
          rw [mul_pow]; norm_num; nlinarith
        linarith [hq.2.2.1]
      · refine lt_of_lt_of_le hq.2.2.2 (ENNReal.ofReal_le_ofReal ?_)
        norm_num
        nlinarith
    have hle1 : rmNormAt (I := I) S q.2 q.1 ≤ (1 / 2 : ℝ) * (r ^ 2)⁻¹ := hrm q hq'
    have hle2 : (1 / 2 : ℝ) * (r ^ 2)⁻¹ ≤ ((ε * r) ^ 2)⁻¹ := by
      have h1 : (1 / 2 : ℝ) * (r ^ 2)⁻¹ = (2 * r ^ 2)⁻¹ := by
        rw [mul_inv]; norm_num
      rw [h1]
      refine inv_anti₀ (sq_pos_of_pos hεr_pos) ?_
      rw [mul_pow]
      nlinarith
    exact hle1.trans hle2
  exact le_iSup (fun s : {r' : ℝ // 0 < r' ∧
      ∀ q ∈ parabolicNeighborhood (I := I) S x t r' (r' ^ 2) (r' ^ 2),
        rmNormAt (I := I) S q.2 q.1 ≤ (r' ^ 2)⁻¹} => ENNReal.ofReal s.1)
    ⟨ε * r, hεr_pos, hmem⟩

/-- Proved simple `ε`-regularity theorem (from `bamEntropy_thm10_3`). -/
theorem bamEntropy_thm10_2 (n : ℕ) :
    BamEntropyThm10_2SimpleStatement.{uE, uH, u} n :=
  bamEntropy_thm10_2_of_thm10_3 n (bamEntropy_thm10_3 n)

end GenericTypeI.Blackbox
