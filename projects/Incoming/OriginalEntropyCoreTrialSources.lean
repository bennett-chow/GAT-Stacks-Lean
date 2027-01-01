/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeEntropyCoreTrial
import OriginalFisherPoleLimitSources

/-! # One compact entropy trial on the whole interval -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)

/-- Choose the trial only after fixing a slab and tolerance.
It must work for every shorter endpoint on that slab. -/
def nativeCompactLogTrialContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (a T B : ℝ), 0 ≤ B →
    (∀ t ∈ Ico a T, ∀ x, -B ≤ S.scalar t x) →
    let g := S.family.metric
    let μ := fun t => riemannianVolumeMeasure II M (g t)
    ∀ {X : Type*} [MetricSpace X] (G : Set X) (j : G → M)
      (P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ) (k : ∀ t, X → Lp ℝ 2 (μ t))
      (ρ : X → ℝ → C^∞⟮II, M; ℝ⟯),
    (∀ t ∈ Ico a T, nativeRegularClock S G j t T (k t) ∧
      CanonicalKahlerPotential.IsKahler (g t) ∧
      ∀ b ∈ Ioo t T, nativeForcingSlab S t b T ∧ nativeForcingHeat S t b T P) →
    (∀ s ∈ Ioo a T, ∀ b ∈ Ioo s T, nativeSublevelGeometry S s b) →
    (∀ z, nativeFixedPoleHeat a T (fun r => nativeRowMeasure (μ r) (k r z)) P) →
    (∀ z, ∀ r ∈ Ioo a T, ⇑(ρ z r) =ᵐ[μ r] k r z) →
    (∀ s b : ℝ, a < s → s < b → b < T → ∃ K : ℝ, 0 ≤ K ∧
      ∀ r ∈ Icc s b, ∀ z x, 0 < ρ z r x ∧ ρ z r x ≤ K) →
    ∀ z, ∀ s ∈ Ioo a T, ∀ b ∈ Ioo s T, ∀ ε : ℝ, 0 < ε →
      let ν := fun r => nativeRowMeasure (μ r) (k r z)
      let q := T - s
      let F := normGradSqFun (g s) (fun x => Real.log (ρ z s x))
      ∃ u : ℝ → C^∞⟮II, M; ℝ⟯, nativeInteriorHeat S s T u ∧ HasCompactSupport (u s) ∧
        nativeCoreSquare S ν u s b ∧
        (∀ t ∈ Ioc s b, nativeSourceHessianBound S ν u s t) ∧
        (∫ x, normGradSqFun (g s) (u s) x ∂ν s) + 2 * q * (∫ x, ΔG (g s) (u s) x ∂ν s) <
          -(q ^ 2 * ∫ x, F x ∂ν s) + ε

open private fisher_log_grad fisher_reweight from
  RicciFlow.Geometry.Flow.RicciFlow.NativeFisherAction

local notation "Sc" => C^∞⟮II, M; ℝ⟯

omit [T2Space M] [SigmaCompactSpace M] in
private lemma trial_agrees {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) (ν : ℝ → Measure M)
    {s t : ℝ} (hs : s ≤ t) (u v : ℝ → Sc) (he : EqOn u v (Icc s t))
    (h : nativeSourceHessianBound S ν v s t) :
    nativeSourceHessianBound S ν u s t := by
  let g := S.family.metric
  let H := fun (w : ℝ → Sc) r => frobeniusSqGradVector (g r) (fun y => gradFun (g r) (w r) y)
  let A := fun w r => ∫ x, H w r x ∂ν r
  have hh : ∀ᵐ r ∂volume.restrict (Ioc s t), H u r = H v r := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with r hr
    unfold H
    rw [he (Ioc_subset_Icc_self hr)]
  have ha : A u =ᵐ[volume.restrict (Ioc s t)] A v := by
    filter_upwards [hh] with r hr
    unfold A
    rw [hr]
  obtain ⟨hq, hi, ht, hn, hb⟩ := h
  refine ⟨?_, ?_, (integrable_congr ha).mpr ht, ?_, ?_⟩
  · intro r hr
    dsimp only
    rw [he hr, he (left_mem_Icc.mpr hs)]
    exact hq r hr
  · change ∀ᵐ r ∂volume.restrict (Ioc s t), Integrable (H u r) (ν r)
    filter_upwards [hh, hi] with r hr hri
    rw [hr]
    exact hri
  · exact hn.trans_eq (integral_congr_ae ha).symm
  · dsimp only
    rw [he (left_mem_Icc.mpr hs), he (right_mem_Icc.mpr hs)]
    exact (congrArg (fun x : ℝ => 2 * x) (integral_congr_ae ha)).trans_le hb

/-- Fix one compact datum on the chosen open core. The two
constructions of its heat agree with P at each positive time
and have identical initial values. -/
theorem native_compact_log_trial {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeCompactLogTrialContract S := by
  intro hS a T B hB hl g μ X _ G j P k ρ hclock hsub hrow hver hcap z s hs b hb ε hε ν q F
  have hs' : s ∈ Ico a T := ⟨hs.1.le, hs.2⟩
  have ha : a ∈ Ico a T := left_mem_Ico.mpr (hs.1.trans hs.2)
  have hp (t) (ht : t ∈ Ico a T) := (hclock t ht).2.2
  obtain ⟨u, hu⟩ := native_compact_entropy_square S hS a s T B hs.1 hB
    (hclock a ha).1.2.2.1 hl G j (k s) (hclock s hs').1 P hp
  have hb' : b ∈ Ico a T := ⟨(hs.1.trans hb.1).le, hb.2⟩
  obtain ⟨U, hU, hfull, htrial⟩ := hu b hb (hsub s hs b hb)
    (hclock s hs').2.1 (hclock b hb').2.1
  obtain ⟨K, hK, hr⟩ := hcap s b hs.1 hb.1 hb.2
  have h0 := hr s (left_mem_Icc.mpr hb.1.le) z
  obtain ⟨χ, d, _, hd, ht, hχ⟩ := native_open_cut_sequence S U b (b - s) hU
  have he (i : ℕ) : Integrable (normGradSqFun (g s) (χ i)) (μ s) ∧
      (∫ x, normGradSqFun (g s) (χ i) x ∂μ s) ≤ d i := by
    have h := ((hχ i).2.2.2 0 (left_mem_Icc.mpr (sub_nonneg.mpr hb.1.le))).2.2
    simpa only [sub_sub_cancel, add_zero] using h
  have hc : ∀ᵐ x ∂μ s, Tendsto (fun i => χ i x) atTop (𝓝 1) := by
    filter_upwards [hfull s] with x hx using ht x hx
  have hpos := fun x => (h0 x).1
  obtain ⟨v, hv, hsup, hmin⟩ := native_entropy_core_trial (g s) (ρ z s) K q ε U
    hpos (fun x => (h0 x).2) (sub_pos.mpr hs.2) hε χ d
    (fun i => ⟨(hχ i).1, (hχ i).2.1, (hχ i).2.2.1⟩) hc hd he
  let f : M →ᵇ ℝ := ⟨⟨v, v.contMDiff.continuous⟩,
    Metric.isBounded_range_iff.mp (hv.isCompact_range v.contMDiff.continuous).isBounded⟩
  obtain ⟨hi, hstart, _, hP, hsq⟩ := htrial f hv v.contMDiff hsup
  have hvs : u f s = v := by ext x; exact hstart x
  refine ⟨u f, hi, by rw [hvs]; exact hv, ?_, ?_, ?_⟩
  · refine hsq (fun t => k t z) (ρ z) K hK ?_ (hrow z)
    intro t ht
    have ht' : t ∈ Ioo a T := ⟨hs.1.trans_le ht.1, ht.2.trans_lt hb.2⟩
    have he := hver z t ht'
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hfamily⟩ :=
      (hclock t ⟨ht'.1.le, ht'.2⟩).1.2.2.2.2.2
    have hm := (hfamily.1 z).2.1
    refine ⟨?_, hm, ?_, he⟩
    · by_contra hn
      exact zero_ne_one ((integral_undef hn).symm.trans hm)
    filter_upwards [he] with x hx
    rw [← hx]
    exact ⟨(hr t ht z x).1.le, (hr t ht z x).2⟩
  · obtain ⟨w, hw⟩ := native_compact_hessian_action S hS a s T hs.1.le G j
      (k s) (hclock s hs').1 P (hp s hs')
    obtain ⟨_, hw0, _, hwP, hH⟩ := hw f hv v.contMDiff
    intro t ht
    refine trial_agrees S ν ht.1.le (u f) (w f) ?_
      (hH ν (hrow z) t ⟨ht.1, ht.2.trans_lt hb.2⟩)
    intro r hr'
    ext x
    rcases hr'.1.eq_or_lt with rfl | hlt
    · exact (hstart x).trans (hw0 x).symm
    have hrt : r ∈ Ioo s T := ⟨hlt, (hr'.2.trans ht.2).trans_lt hb.2⟩
    exact (hP r hrt x).1.trans (hwP r hrt x).1.symm
  · have hw (f : M → ℝ) : (∫ x, f x ∂ν s) = ∫ x, ρ z s x * f x ∂μ s :=
      (fisher_reweight (μ s) (k s z) (hver z s hs) hpos f).2
    have hlog : (fun x => ρ z s x * F x) = rowFisherDensity (g s) (ρ z s) :=
      fisher_log_grad (g s) (ρ z s) hpos
    rw [hvs, hw, hw (ΔG (g s) v), hw F, hlog]
    exact hmin

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_compact_log_trial))

end DifferentialGeometry.PDE.RicciFlow
end
