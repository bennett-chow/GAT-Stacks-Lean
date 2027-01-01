/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.ContinuousPotentialDifferenceErrorChoices
import RicciFlow.Bamler.Structure.PotentialDifferenceExplicitSmallBudgetParameters
import RicciFlow.Bamler.Structure.PotentialDifferenceErrorBudgets
import RicciFlow.Bamler.Structure.SplittingMixedTimeTransport
import RicciFlow.Analysis.Heat.Evolving.IntervalKernel
import RicciFlow.Geometry.Flow.RicciFlow.IntervalSolution

/-! # One continuous error cutoff for an original potential-difference family

The same numerical cutoff precedes all original geometry and index families.
Actual mixed-time transport gives base-to-each bounds; the original interval
and canonical kernel supply the small budgets in the unweighted dependency
of Bamler III `Cl_bounds_zi`. Transfer and almost-static caps remain explicit.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Structure
open scoped Manifold ContDiff ENNReal Topology
namespace RicciFlow.Bamler.Structure
universe u v w z
private local instance {X : Type w} [TopologicalSpace X] : MeasurableSpace X := borel X
private local instance {X : Type w} [TopologicalSpace X] : BorelSpace X := ⟨rfl⟩

/-- One continuous scalar cutoff controls every original base-to-pole test budget.
All interval admissions and analytic slab data follow from the original flow. -/
theorem exists_continuous_original_family_potentialDifference_small_budget
    (n : ℕ) (hn : 0 < n) :
    ∃ δ₀ : C({z : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ //
      0 < z.2.2.1 ∧ 0 < z.2.2.2.1 ∧ 0 < z.2.2.2.2.2}, ℝ),
      (∀ z, let Y := z.1.1
        let D := z.1.2.1
        let β := z.1.2.2.1
        let θ := z.1.2.2.2.1
        let L := z.1.2.2.2.2.1
        let ρ := z.1.2.2.2.2.2
        0 < δ₀ z ∧ δ₀ z < 1 ∧
          ∀ δ : ℝ, δ ≤ δ₀ z → θ ≤ L →
            potentialDifferenceHessianError n Y D β θ L δ ≤ ρ / 2 ∧
              potentialDifferenceHeatError n Y D β θ L δ ≤ ρ) ∧
      ∀ {E : Type u} {H : Type v} {M : Type w}
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
      [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
      [T2Space M] [CompactSpace M] [ConnectedSpace M] (hdim : Module.finrank ℝ E = n),
      letI : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; exact Nat.ne_of_gt hn⟩
      ∀ {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J)
      (hinterval : OrdConnected J.carrier) (_hregular : interior J.carrier ⊆ J.regular)
      (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric J.carrier)
      (θ L ζ : ℝ) (hθ : 0 < θ) (_hlength : θ ≤ L) (hζ : 0 < ζ),
      let K := intervalHeatKernel S.base.metric hinterval hflow.metric_local_extension
      let hK := isEvolvingHeatKernelOn_intervalHeatKernel S.base.metric hinterval
        hflow.metric_local_extension
      let ρ := potentialDifferenceExplicitSmallBudgetErrorTolerance n θ L ζ
      let hρ : 0 < ρ :=
        (potentialDifferenceExplicitSmallBudgetErrorTolerance_spec n θ L hζ).1
      ∀ {ι : Type z} {δ Y D : ℝ} (U : ι → ℝ) (p : ι → M) (i₀ : ι)
        (h : ∀ i, IsAlmostSelfsimilar S K (U i) δ 1 (p i))
        (horder : ∀ i, U i₀ ≤ U i) (_hsep : ∀ i, |U i₀ - U i| ≤ 1)
        (hδ10 : δ ≤ 1 / 10)
        (_hcap : let B := (((n : ℝ) / (2 * θ)) + 1) / 2
          let κ := potentialDifferenceRicciGapCutoff 1 B ρ
          let e := potentialDifferenceStaticTolerance θ L 1 ρ
          δ ≤ min (potentialDifferenceTransferThreshold n Y (2 * D) 1 θ L)
            (min e (twoPoleAlmostStaticThreshold n Y (2 * D) κ e)))
        (_herror : δ ≤ δ₀ ⟨(Y, 2 * D, 1, θ, L, ρ), zero_lt_one, hθ, hρ⟩)
        (_hanchor : ∀ i, -Y ≤ pointedNashEntropy S.base.metric K (U i - 1) (U i) (p i)),
      let T := U i₀
      let a := splittingStart T δ 1
      let haT : a < T := sub_lt_self T
        (mul_pos (inv_pos.mpr (h i₀).epsilon_pos) (sq_pos_of_pos (h i₀).radius_pos))
      let haU : ∀ i, splittingStart (U i) δ 1 < U i := fun i => sub_lt_self (U i)
        (mul_pos (inv_pos.mpr (h i).epsilon_pos) (sq_pos_of_pos (h i).radius_pos))
      let hslab : ∀ i, Icc a (U i) ⊆ J.carrier := fun i => hinterval.out
        ((h i₀).time_domain ⟨le_rfl, haT.le⟩) ((h i).time_domain ⟨(haU i).le, le_rfl⟩)
      let hKs := fun i => hK a (U i) (haT.trans_le (horder i)) (hslab i)
      let hav : a ≤ T - 10 := by
        have hinv := inv_anti₀ (h i₀).epsilon_pos hδ10
        norm_num at hinv
        simpa only [a, splittingStart, one_pow, mul_one] using sub_le_sub_left hinv T
      let haw : a ≤ T - 1 := hav.trans (by linarith)
      let hwT : T - 1 ≤ T := by linarith
      let hvT : T - 10 ≤ T := by linarith
      (∀ i, (riemannianWassersteinOne (S.base.metric (T - 1))
        (conjugateKernelProbability S.base.metric K (hKs i)
          haw (hwT.trans (horder i)) le_rfl (p i))
        (conjugateKernelProbability S.base.metric K (hKs i)
          hav hvT (horder i) (p i₀))).toReal ≤ D) →
      (∀ i, (riemannianWassersteinOne (S.base.metric (T - 1))
        (conjugateKernelProbability S.base.metric K (hKs i)
          haw hwT (horder i) (p i₀))
        (conjugateKernelProbability S.base.metric K (hKs i)
          haw (hwT.trans (horder i)) le_rfl (p i))).toReal ≤ 2 * D) ∧
      Icc (T - L) (T - θ) ⊆ J.carrier ∧
      ∀ i, let g := S.base.metric
      let u := kernelPotentialDifference g K T (U i) 1 (p i₀) (p i)
      (∫ t in (T - L)..(T - θ), ∫ x,
        (Real.sqrt (T - t))⁻¹ * |deriv (fun z => u z x) t| +
          normSq0S (g t) x 2 (hessTensorAt (g t) (u t) x)
            ∂conjugateKernelMeasure g K T (p i₀) t) ≤ ζ := by
  obtain ⟨δ₀, hδ₀⟩ := exists_continuous_potentialDifference_error_cutoff hn
  refine ⟨δ₀, hδ₀, ?_⟩
  intro E H M _ _ _ _ I _ _ _ _ _ _ _ hdim
  subst n
  let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt hn⟩
  dsimp only
  intro J S hinterval hregular hflow θ L ζ hθ hlength hζ
    ι δ Y D U p i₀ h horder hsep hδ10 hcap herror hanchor hD
  let K := intervalHeatKernel S.base.metric hinterval hflow.metric_local_extension
  let n := Module.finrank ℝ E
  let ρ := potentialDifferenceExplicitSmallBudgetErrorTolerance n θ L ζ
  have hρ := potentialDifferenceExplicitSmallBudgetErrorTolerance_spec n θ L hζ
  have herr := (hδ₀ ⟨(Y, 2 * D, 1, θ, L, ρ), zero_lt_one, hθ, hρ.1⟩).2.2
    δ herror hlength
  let T := U i₀
  let a := splittingStart T δ 1
  have haT : a < T := sub_lt_self T
    (mul_pos (inv_pos.mpr (h i₀).epsilon_pos) (sq_pos_of_pos (h i₀).radius_pos))
  have haU (i : ι) : splittingStart (U i) δ 1 < U i := sub_lt_self (U i)
    (mul_pos (inv_pos.mpr (h i).epsilon_pos) (sq_pos_of_pos (h i).radius_pos))
  have hslab (i : ι) : Icc a (U i) ⊆ J.carrier := hinterval.out
    ((h i₀).time_domain ⟨le_rfl, haT.le⟩) ((h i).time_domain ⟨(haU i).le, le_rfl⟩)
  have hKs (i : ι) := isEvolvingHeatKernelOn_intervalHeatKernel S.base.metric hinterval
    hflow.metric_local_extension a (U i) (haT.trans_le (horder i)) (hslab i)
  have hav : a ≤ T - 10 := by
    have hinv := inv_anti₀ (h i₀).epsilon_pos hδ10
    norm_num at hinv
    simpa only [a, splittingStart, one_pow, mul_one] using sub_le_sub_left hinv T
  have haw : a ≤ T - 1 := hav.trans (by linarith)
  have hwT : T - 1 ≤ T := by linarith
  have hvT : T - 10 ≤ T := by linarith
  have hpair (i : ι) : (riemannianWassersteinOne (S.base.metric (T - 1))
      (conjugateKernelProbability S.base.metric K (hKs i) haw hwT (horder i) (p i₀))
      (conjugateKernelProbability S.base.metric K (hKs i)
        haw (hwT.trans (horder i)) le_rfl (p i))).toReal ≤ 2 * D := by
    have hbase : (riemannianWassersteinOne (S.base.metric (T - 1))
        (conjugateKernelProbability S.base.metric K (hKs i) haw hwT (horder i) (p i₀))
        (conjugateKernelProbability S.base.metric K (hKs i) hav hvT (horder i) (p i₀))).toReal
          ≤ D := hD i₀
    have hh := kernel_common_time_wasserstein_le_of_mixed_time_bounds (hKs i)
      haw hav hwT hvT (hwT.trans (horder i)) (horder i) le_rfl (p i₀) (p i) hbase (hD i)
    linarith only [hh]
  have hS := hflow.isSolutionOn_of_ordConnected hinterval haT (hslab i₀)
  have hg (i : ι) :=
    metricFamilyLocallySmoothOn_of_locallySmoothOn hflow.metric_local_extension (hslab i)
  have hreg (i : ι) : Ioo a (U i) ⊆ J.regular :=
    ((isOpen_Ioo.subset_interior_iff).mpr (Ioo_subset_Icc_self.trans (hslab i))).trans hregular
  have hw : T - 1 ∈ Icc (T - (1 : ℝ)⁻¹) T := by
    simpa only [inv_one, mem_Icc] using And.intro le_rfl hwT
  let η := twoPoleInnerBand θ L 1
  have hη := twoPoleInnerBand_spec hθ L 1
  have hδtransfer : δ ≤ potentialDifferenceTransferThreshold n Y (2 * D) 1 θ L :=
    hcap.trans (min_le_left _ _)
  have hδη₀ : δ ≤ twoPoleInnerBand θ L (1 : ℝ)⁻¹ / 2 :=
    hδtransfer.trans (min_le_right _ _)
  have hδη : δ ≤ η / 2 := by simpa only [inv_one] using hδη₀
  have hδε : δ ≤ η := hδη.trans (by linarith only [hη.1.1])
  have hband := (two_pole_long_band_subset_inner_bands (T := T) (U := T) (L := L)
    hθ le_rfl (by simp : T - T ≤ (1 : ℝ))).1
  have hsd : T - L ≤ T - θ := sub_le_sub_left hlength T
  have haη : a ≤ splittingStart T η 1 :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right
      (inv_anti₀ (h i₀).epsilon_pos hδε) (sq_nonneg (1 : ℝ))) T
  have has : a ≤ T - L := haη.trans (hband (left_mem_Icc.mpr hsd)).1
  have hcarrier : Icc (T - L) (T - θ) ⊆ J.carrier := fun t ht =>
    hslab i₀ ⟨has.trans ht.1, ht.2.trans (sub_le_self T hθ.le)⟩
  refine ⟨hpair, hcarrier, ?_⟩
  intro i
  have hsep' : |T - U i| ≤ (1 : ℝ)⁻¹ := by simpa only [inv_one] using hsep i
  exact (h i₀).kernelPotentialDifference_small_budget_of_error_budgets
    (ρ := ρ) (ζ := ζ) (h i) hS (hKs i) (hg i) (hreg i) (hslab i) le_rfl
    (horder i) le_rfl zero_lt_one hθ hρ.1 hlength (horder i) hρ.2.2 hcap
    herr.1 herr.2 (hanchor i₀) (hanchor i) hsep' hw (hpair i)

end RicciFlow.Bamler.Structure
