/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.InteriorTangentSequence
import RicciFlow.Bamler.Structure.IntervalSelfsimilarEntropy

/-! # Physical almost selfsimilarity at shrinking original radii

The entropy and soliton errors refer to the compact physical Ricci flow, with
its actual kernel and the same poles that converge to the infinitesimal tangent.
-/
noncomputable section
open Set Filter MeasureTheory Bamler Manifold DifferentialGeometry
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open RicciFlow.Bamler.Structure RicciFlow.Bamler.Regularity
open scoped Topology ENNReal NNReal Manifold
universe u
namespace BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
private local instance : NeZero (Module.finrank ℝ (Euc 4)) := ⟨by simp [Euc]⟩
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
  {t : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))} (E : InteriorTangentSequence B t Q)

/-- The entropy in dimensionless tangent units, evaluated against the original kernel. -/
abbrev nash (i : ℕ) (τ : ℝ) : ℝ :=
  B.interiorNash (E.index i) t (E.point i).val (τ/(E.scale i : ℝ)^2)

/-- Uniform convergence for all waiting times in any fixed positive compact interval. -/
theorem tendstoUniformlyOn_nash {a b : ℝ} (ha : 0 < a) :
    TendstoUniformlyOn E.nash (fun _ => E.entropy) atTop (Icc a b) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hi : Tendsto (fun i : ℕ => ((i : ℝ)+1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  filter_upwards [hi.eventually_lt_const ha, hi.eventually_lt_const hε,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop b] with i hia hiε hib τ hτ
  rw [dist_comm, Real.dist_eq]
  exact (E.flat i τ ⟨hia.le.trans hτ.1,by linarith only [hτ.2, hib]⟩).trans hiε

/-- At each fixed magnification of the innermost scale, the physical pole becomes
arbitrarily selfsimilar in the sense of Bamler III. -/
theorem eventually_isAlmostSelfsimilar {ε r : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (hr : 0 < r) :
    ∀ᶠ i in atTop, IsAlmostSelfsimilar (B.originalSolution (E.index i))
      (B.normalizedKernel (E.index i)) t ε (r/(E.scale i : ℝ)) (E.point i).val := by
  obtain ⟨A,hA⟩ := B.exists_original_entropy_floor
  let δ := nashSelfsimilarThreshold (Module.finrank ℝ (Euc 4)) (-A) ε
  have hδ : 0 < δ := nashSelfsimilarThreshold_pos _ _ hε.1
  have hτ (u : ℝ) (hu : 0 < u) : Tendsto (fun i => E.nash i u) atTop (𝓝 E.entropy) :=
    (E.tendstoUniformlyOn_nash hu).tendsto_at (right_mem_Icc.mpr le_rfl)
  have h₁ := hτ _ (mul_pos hδ (sq_pos_of_pos hr))
  have h₂ := hτ _ (mul_pos (inv_pos.mpr hδ) (sq_pos_of_pos hr))
  have hdiff := h₁.sub h₂
  rw [sub_self] at hdiff
  have hnonpos : t ≤ 0 := (E.time_mem 0).2
  have hband := E.strictMono.tendsto_atTop.eventually
    (eventually_subset_physicalWindow (t-1) t (fun _ h => h.2.trans hnonpos))
  have hsq : Tendsto (fun i => (E.scale i : ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (n := 2) (by decide)).comp E.diverges
  filter_upwards [hdiff.eventually_lt_const hδ,hband,
    hsq.eventually_ge_atTop (max (δ⁻¹*r^2) (r^2))] with i hi hband hscale
  let a : ℝ := E.scale i
  have ha : 0 < a := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (E.nonzero i).out)
  have ha₂ : 0 < a^2 := sq_pos_of_pos ha
  have hh (u : ℝ) (hu : 0 ≤ u) (hs : u*r^2 ≤ a^2) :
      t - u*(r/a)^2 ∈ Icc (t-1) t := by
    rw [div_pow, ← mul_div_assoc]
    exact ⟨sub_le_sub_left ((div_le_one ha₂).mpr hs) _,
      sub_le_self _ (div_nonneg (mul_nonneg hu (sq_nonneg _)) ha₂.le)⟩
  have hstart := hh δ⁻¹ (inv_nonneg.mpr hδ.le) ((le_max_left _ _).trans hscale)
  have hanchor := hh 1 zero_le_one (by rw [one_mul]; exact (le_max_right _ _).trans hscale)
  rw [one_mul] at hanchor
  apply isAlmostSelfsimilar_of_nash_drop_on_interval (B.originalSolution (E.index i))
    ordConnected_Ioc (interior_subset_regular _) (B.ricci _) (B.rescaled _) hδ hε (div_pos hr ha)
    ((Icc_subset_Icc_left hstart.1).trans hband) le_rfl
  · rw [neg_neg]
    exact hA _ _ (hband hanchor) _ (E.time_mem i) (sub_lt_self _ (sq_pos_of_pos (div_pos hr ha))) _
  · change B.interiorNash _ t _ (δ*(r/a)^2) - δ ≤ B.interiorNash _ t _ (δ⁻¹*(r/a)^2)
    change B.interiorNash _ _ _ (δ*r^2/a^2) - B.interiorNash _ _ _ (δ⁻¹*r^2/a^2) < δ at hi
    simp only [div_pow, ← mul_div_assoc]
    linarith only [hi]

end BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence
