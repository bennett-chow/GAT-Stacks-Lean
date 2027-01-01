/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Sequences

/-!
# Compactness of finite-dimensional orthogonal planes

A convergent orthonormal frame determines a limiting
plane of the same dimension and convergence of its actual orthogonal projection
in operator norm. The zero-dimensional plane is included.
-/

open Filter Set Metric
open scoped Topology
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {ι : Type*}

/-- Finite orthonormal frames form a compact set in a finite-dimensional real
inner product space, including the empty frame. -/
theorem isCompact_setOf_orthonormal [Finite ι] : IsCompact {v : ι → E | Orthonormal ℝ v} := by
  classical
  let := Fintype.ofFinite ι
  have hc : IsClosed {v : ι → E | Orthonormal ℝ v} := by
    simp only [orthonormal_iff_ite, ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_eq ((continuous_apply i).inner (continuous_apply j)) continuous_const
  apply (isCompact_closedBall (0 : ι → E) 1).of_isClosed_subset hc
  intro v hv
  rw [mem_closedBall, dist_zero_right]
  exact (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i => (hv.norm_eq_one i).le

namespace Orthonormal

/-- The actual projection onto the span of an orthonormal frame is its sum of
rank-one projections. -/
theorem starProjection_span_eq_sum_rankOne [Fintype ι] {v : ι → E} (hv : Orthonormal ℝ v) :
    (Submodule.span ℝ (range v)).starProjection =
      ∑ i, InnerProductSpace.rankOne ℝ (v i) (v i) := by
  classical
  have hb : Orthonormal ℝ (Module.Basis.span hv.linearIndependent) := by
    convert orthonormal_span hv using 1
    funext i
    exact Subtype.ext (Module.Basis.coe_span_apply hv.linearIndependent i)
  let b := (Module.Basis.span hv.linearIndependent).toOrthonormalBasis hb
  have he (i : ι) : (b i : E) = v i := by
    simp only [b, Module.Basis.coe_toOrthonormalBasis, Module.Basis.span_apply]
  simpa only [he] using b.starProjection_eq_sum_rankOne

/-- Convergence of orthonormal frames gives operator-norm convergence of the
actual projections onto their spans. -/
theorem tendsto_starProjection_span [Finite ι]
    {J : Type*} {l : Filter J} {vs : J → ι → E} {v : ι → E}
    (hvs : ∀ j, Orthonormal ℝ (vs j)) (hv : Orthonormal ℝ v)
    (hlim : Tendsto vs l (𝓝 v)) :
    Tendsto (fun j => (Submodule.span ℝ (range (vs j))).starProjection) l
      (𝓝 (Submodule.span ℝ (range v)).starProjection) := by
  classical
  let := Fintype.ofFinite ι
  have hcont : Continuous (fun w : ι → E =>
      ∑ i, InnerProductSpace.rankOne ℝ (w i) (w i)) := by
    apply continuous_finsetSum
    intro i _
    exact ((InnerProductSpace.rankOne ℝ).continuous.comp
      (continuous_apply i)).clm_apply (continuous_apply i)
  simpa only [Function.comp_def, starProjection_span_eq_sum_rankOne hv,
    starProjection_span_eq_sum_rankOne (hvs _)] using hcont.tendsto v |>.comp hlim

end Orthonormal

namespace Submodule

/-- A sequence of planes of one fixed dimension has a subsequence whose actual
orthogonal projections converge in operator norm to a plane of that dimension.
No bases or candidate limiting plane need to be supplied by the caller. -/
theorem exists_subsequence_tendsto_starProjection_of_finrank_eq
    (Ps : ℕ → Submodule ℝ E) {k : ℕ}
    (hdim : ∀ i, Module.finrank ℝ (Ps i) = k) :
    ∃ P : Submodule ℝ E, Module.finrank ℝ P = k ∧
      ∃ s : ℕ → ℕ, StrictMono s ∧
        Tendsto (fun i => (Ps (s i)).starProjection) atTop (𝓝 P.starProjection) := by
  classical
  let bs (i : ℕ) : OrthonormalBasis (Fin k) ℝ (Ps i) :=
    (stdOrthonormalBasis ℝ (Ps i)).reindex (finCongr (hdim i))
  let vs (i : ℕ) (j : Fin k) : E := bs i j
  have hon (i : ℕ) : Orthonormal ℝ (vs i) := by
    simpa only [vs, Submodule.coe_subtypeₗᵢ, Submodule.coe_subtype, Function.comp_def] using
      (bs i).orthonormal.comp_linearIsometry (Ps i).subtypeₗᵢ
  have hspan (i : ℕ) : Submodule.span ℝ (range (vs i)) = Ps i := by
    apply (Submodule.span_range_subtype_eq_top_iff (Ps i) (fun j => (bs i j).property)).mp
    exact (bs i).toBasis.span_eq
  obtain ⟨v, hv, s, hs, hlim⟩ :=
    (isCompact_setOf_orthonormal (E := E) (ι := Fin k)).tendsto_subseq hon
  refine ⟨Submodule.span ℝ (range v), ?_, s, hs, ?_⟩
  · simpa only [Fintype.card_fin] using finrank_span_eq_card hv.linearIndependent
  · simpa only [Function.comp_def, hspan] using
      Orthonormal.tendsto_starProjection_span (fun i => hon (s i)) hv hlim

end Submodule
