/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.EntropyFlatTangent
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OriginalSourceIntervals

/-! # Constant-scale entropy limits for the canonical physical correspondences

Even if a growing physical window uses a different fundamental solution
from the one selected on the half-time slab, the two agree throughout
their common physical domain by uniqueness for the closed heat equation.
Hence the actual canonical source pair has the selected Nash limit at every
fixed positive waiting time.
-/
noncomputable section
open Set Filter MeasureTheory Bamler Manifold DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open RicciFlow.Bamler.Entropy
open scoped Topology NNReal ENNReal ContDiff Manifold
namespace BryantBlueprint.EntropyFlatTangent
universe u
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
variable {S : ClosedFlowSource.{u}} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
variable (E : EntropyFlatTangent S Q) (B : PhysicalSourceSlabs E.toPhysicalTangentSequence)

/-- The actual pointed Nash entropy of the selected canonical closed source. -/
def canonicalEntropy (j : ℕ) (τ : ℝ) : ℝ :=
  pointedNashEntropy (B.originalSolution j).base.metric (B.normalizedKernel j) (-τ) 0
    ((S.coords (E.physicalPoleTime (B.index j))).symm (E.physicalPole (B.index j)))

/-- Uniqueness of the original positive fundamental solution transfers the
entropy estimate to every canonical physical window of the selected sequence. -/
theorem canonicalEntropy_eq (j : ℕ) {τ : ℝ} (hτ : 0 < τ) (hτj : τ ≤ (j : ℝ) + 1) :
    E.canonicalEntropy B j τ = pointedNashEntropy (E.physicalMetricFamily (B.index j))
      (rescaledKernel (Module.finrank ℝ (Euc 4)) (E.kernel (B.index j))
        (E.metricDilation (B.index j)) (E.physicalPoleTime (B.index j))) (-τ) 0
      ((S.coords (E.physicalPoleTime (B.index j))).symm (E.physicalPole (B.index j))) := by
  let n := B.index j
  let b := E.physicalPoleTime n
  let c := E.metricDilation n
  have hc : 0 < c := E.metricDilation_pos n
  have hb := (E.flat n).1
  have hin : (j : ℝ) ≤ n := by exact_mod_cast B.strictMono.id_le j
  have hb' : ((j : ℝ)+1)/c ≤ (b : ℝ)/2 :=
    (div_le_div_of_nonneg_right (add_le_add_left hin 1) hc.le).trans hb
  have hj : 0 < (j : ℝ) + 1 := by positivity
  have hhalf : 0 < (S.halfTime b : ℝ) := (div_pos hj hc).trans_le hb'
  have hab := B.initial_formula j
  change (B.initial j : ℝ) = (b : ℝ) - ((j : ℝ)+1)/c at hab
  have hhalf' : (S.halfTime b : ℝ) ≤ B.initial j := by
    change (b : ℝ)/2 ≤ _
    rw [hab]
    linarith
  have hit : (B.initial j : ℝ) < b := by rw [hab]; exact sub_lt_self _ (div_pos hj hc)
  have hg := S.metricFamilyLocallySmoothOn hhalf (hhalf'.trans hit.le) b.2.2
  have hu := ((E.original n).restrict hg hhalf' hit le_rfl).unique (B.fundamental j)
  have he (x y : S.Space) : B.normalizedKernel j x 0 y (-τ) =
      rescaledKernel (Module.finrank ℝ (Euc 4)) (E.kernel n) c b x 0 y (-τ) := by
    simp only [PhysicalSourceSlabs.normalizedKernel, rescaledKernel, zero_div, add_zero]
    apply congrArg (fun z : ℝ => c ^ (-(Module.finrank ℝ (Euc 4) : ℝ) / 2) * z)
    apply hu (x := (((b : ℝ), x), ((b : ℝ) + -τ/c, y)))
    change (B.initial j : ℝ) ≤ (b : ℝ) + -τ/c ∧ (b : ℝ) + -τ/c < b ∧ (b : ℝ) ≤ b
    rw [hab, neg_div]
    exact ⟨by linarith [div_le_div_of_nonneg_right hτj hc.le],
      by linarith [div_pos hτ hc], le_rfl⟩
  unfold canonicalEntropy pointedNashEntropy
  simp_rw [he]
  rfl

/-- The same physical entropy limit is uniform on compact positive intervals
of waiting times, for every choice of canonical physical slabs. -/
theorem tendstoUniformlyOn_canonicalEntropy {a b : ℝ} (ha : 0 < a) :
    TendstoUniformlyOn (E.canonicalEntropy B) (fun _ => E.entropy) atTop (Icc a b) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hlim : Tendsto (fun j : ℕ => (((B.index j : ℕ) : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp B.strictMono.tendsto_atTop
  filter_upwards [hlim.eventually_lt_const ha, hlim.eventually_lt_const hε,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop b] with j hj hjε hjb τ hτ
  have hmem : τ ≤ (j : ℝ)+1 := by linarith [hτ.2]
  have hindex : (j : ℝ) ≤ (B.index j : ℝ) := by exact_mod_cast B.strictMono.id_le j
  rw [dist_comm, Real.dist_eq, E.canonicalEntropy_eq B j (ha.trans_le hτ.1) hmem]
  exact ((E.flat (B.index j)).2 τ ⟨hj.le.trans hτ.1,by linarith⟩).trans hjε

/-- On every fixed positive scale the canonical pointed Nash entropies tend
to the same real number at the actual second poles. -/
theorem tendsto_canonicalEntropy {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun j => E.canonicalEntropy B j τ) atTop (𝓝 E.entropy) :=
  (E.tendstoUniformlyOn_canonicalEntropy B hτ).tendsto_at (right_mem_Icc.mpr le_rfl)

end BryantBlueprint.EntropyFlatTangent
