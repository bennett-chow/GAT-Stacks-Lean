/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeCoreExhaustion
import OriginalDominatedMassLimitSources

/-! # Physical Laplacian pairing on the compact core -/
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

/-- A single full measure open set works for all rows and compact
sources. The scalar path and the density are prescribed. The initial
Laplacian is tested on the actual smooth compact source. -/
def nativeCoreLaplacianPairingContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (a c b K : ℝ), a < c → c < b → Ico a b ⊆ D.regular →
    let T := c - a
    let g := S.family.metric
    let μ := fun r => riemannianVolumeMeasure II M (g r)
    let m := fun t => μ (a + t)
    let ν := volume.restrict (Ioo 0 T)
    let C := fun t x => metricScalarAt (g (a + t)) x ^ 2 / 2 +
      tensorSq (g (a + t)) (ricciBilinear (g (a + t))) x
    0 ≤ K → (∀ r ∈ Ioo a b, ∀ x, -K ≤ metricScalarAt (g r) x) →
    slabLogLaplacian S a T → IsFiniteMeasure (μ a) →
    nativeSublevelGeometry S a c → IsKahler (g a) → IsKahler (g c) →
    ∃ U : TopologicalSpace.Opens M, nativeOpenLogSlab S U c T ∧
      (∀ r, ∀ᵐ x ∂μ r, x ∈ (U : Set M)) ∧
      ∀ (k : ∀ r, Lp ℝ 2 (μ r)) (f : ℝ → C^∞⟮II, M; ℝ⟯) (B : ℝ), 0 ≤ B →
      (∀ r ∈ Icc a c, Integrable (k r : M → ℝ) (μ r) ∧ (∫ x, k r x ∂μ r) = 1 ∧
        (∀ᵐ x ∂μ r, 0 ≤ k r x ∧ k r x ≤ B) ∧ f r =ᵐ[μ r] k r) →
      (∀ r ∈ Ico a c, ∀ h : M →ᵇ ℝ, ‖h‖ ≤ 1 →
        ∃ V, nativeContinuousHeat S r b V ∧ V r = h ∧ (∀ u ∈ Icc r c, ∀ x, |V u x| ≤ 1) ∧
          (∫ x, k r x * h x ∂μ r) = ∫ x, V c x * k c x ∂μ c) →
      ∀ (u : ℝ → C^∞⟮II, M; ℝ⟯) (H : ℝ), 0 ≤ H →
        HasCompactSupport (u a) → tsupport (u a : M → ℝ) ⊆ (U : Set M) →
        ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc a c ×ˢ (univ : Set M)) →
        ContMDiffOn (𝓘(ℝ, ℝ).prod II) 𝓘(ℝ) ∞ (fun p : ℝ × M => u p.1 p.2)
          (Ioo a c ×ˢ (univ : Set M)) →
        (∀ r ∈ Ioo a c, ∀ x, |u r x| ≤ H) →
        (∀ r ∈ Ioo a c, ∀ x, HasDerivAt (fun s => u s x) (ΔG (g r) (u r) x) r) →
        let A := ((∫ x, normGradSqFun (g a) (u a) x ∂μ a) + H ^ 2 * ∫ t, ∫ x, C t x ∂m t ∂ν) / 2
        let y := fun r => ∫ x, f r x * ΔG (g r) (u r) x ∂μ r
        let R := fun r x => 2 * tensorPair (g r) (ricciBilinear (g r)) (hessFun (g r) (u r)) x
        let q := fun t => ∫ x, f (a + t) x * R (a + t) x ∂m t
        let P := fun t => y a + ∫ s in Ioo 0 t, q s
        nativeActionBound ν m (fun t =>
          tensorSq (g (a + t)) (hermitianHessian (g (a + t)) (u (a + t)))) A ∧
        Integrable q ν ∧ P 0 = y a ∧ AbsolutelyContinuousOnInterval P 0 T ∧
        (∀ᵐ t ∂ν, HasDerivAt P (q t) t) ∧ (fun t => y (a + t)) =ᵐ[ν] P

open private shifted_data from OriginalExhaustedHeatTrialSources
open private regular_volume_bound from RicciFlow.Geometry.Flow.RicciFlow.NativeCommonNets

/-- Derive the projected action and the signed pairing simultaneously
for the given heat path. No limiting second derivative is selected. -/
theorem native_core_laplacian_pairing {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeCoreLaplacianPairingContract S := by
  intro hS a c b K ha hc hr T g μ m ν C hK hsc hl hμ hG hka hkc
  obtain ⟨hkg, hJ, hi, U, hu, hfull, hex⟩ := native_core_exhaustion S a c ha hG
  refine ⟨U, hu, hfull, ?_⟩
  intro k f B hB hk hrow u H hH hs hsub hcont hsm hb hd A y R q P
  obtain ⟨ρ, l, hΩ, hm, he, hsupp, htail, hall⟩ := hex _ hs hsub
  let W := fun j => nativeStrictSublevel (ρ j) (l j)
  let _σ (j : ℕ) : SigmaCompactSpace (nativeStrictSublevel (ρ j) (l j)) :=
    isSigmaCompact_iff_sigmaCompactSpace.mp (Geometry.isSigmaCompact_of_isOpen II (W j).isOpen)
  let O := fun j => (W j : Set M)
  let Ω := fun j => domain (ρ j) (l j)
  let v := fun t => u (a + t)
  have hT := sub_pos.mpr ha
  have hreg : Icc (c - (c - a)) c ⊆ D.regular := by
    rw [sub_sub_cancel]
    exact fun r h => hr ⟨h.1, h.2.trans_lt hc⟩
  have time (t : ℝ) (ht : t ∈ Ioo 0 T) : a + t ∈ Ioo a c :=
    ⟨lt_add_of_pos_right _ ht.1, by unfold T at ht; linarith [ht.2]⟩
  have hg (t : ℝ) (ht : t ∈ Icc 0 T) : IsKahler (g (a + t)) := by
    rcases ht.1.eq_or_lt with h | h
    · rwa [← h, add_zero]
    rcases ht.2.eq_or_lt with h' | h'
    · rwa [h', show a + T = c by unfold T; ring]
    exact hkg _ (time t ⟨h, h'⟩)
  obtain ⟨hcomp, hcon, hval⟩ := shifted_data S ha u hcont hsm hb hd
  simp only [add_zero] at hval
  have lev := native_supported_level_pairing S hS c _ hT hreg (u a) H
    (u a).contMDiff hs hH hval
  dsimp only at lev
  rw [sub_sub_cancel] at lev
  choose F w hw hact hp using fun j => lev hg hi hJ (ρ j) (l j) (hsupp j).1
    (hΩ j).2.1 (hsupp j).2.2.1 (hsupp j).2.2.2
  -- Keep a + 0 in the prefix formula until both domain expressions agree.
  -- Only the initial energy in the action needs normalization here.
  rw [add_zero] at hact
  have hmem (j) : nativeKilledMember S c hT (ρ j) (l j) (v 0) H (w j) := by
    simpa only [v, add_zero] using hw j
  have htst := native_killed_test_limit S hS c _ hT hreg ρ l H K w (fun t => v t)
    U hK hm he hu hmem hcomp hcon
  dsimp only at htst
  rw [sub_sub_cancel] at htst
  have htst' := htst (fun t ht => hsc _ ⟨(time t ht).1, (time t ht).2.trans hc⟩)
  have hslice : ∀ᵐ t ∂ν, IsKahler (g (a + t)) ∧
      (∀ᵐ x ∂m t, ∀ᶠ j in atTop, x ∈ Ω j) ∧
      (∀ j, ∀ x ∈ O j, ContMDiffAt II 𝓘(ℝ) ∞ (w j t) x) ∧
      nativeScalarTestLimit (g (a + t)) O (fun j => w j t) (v t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    refine ⟨hg t (Ioo_subset_Icc_self ht), hall t, ?_, htst' t ht⟩
    intro j x hx
    obtain ⟨_, _, _, _, _, _, _, _, hlift, hj, _⟩ := hw j
    rw [hlift t]
    exact ((hj t ht).1 ⟨x, hx⟩).2
  let M₀ := ENNReal.ofReal (Real.exp (K * (b - a))) • μ a
  have hM : IsFiniteMeasure M₀ := Measure.smul_finite _ ENNReal.ofReal_ne_top
  have hv : ∀ᵐ t ∂ν, IsFiniteMeasure (m t) ∧ (m t).real univ ≤ M₀.real univ ∧
      Integrable (C t) (m t) := by
    filter_upwards [hi, ae_restrict_mem measurableSet_Ioo] with t hit ht
    have hle : m t ≤ M₀ :=
      regular_volume_bound S hS hK hr hsc ⟨(time t ht).1, (time t ht).2.trans hc⟩
    exact ⟨isFiniteMeasure_of_le M₀ hle, ENNReal.toReal_mono (measure_ne_top _ _) (hle _), hit⟩
  obtain ⟨hz, hlim, _⟩ := native_open_reverse_limit S hS a c b K B ha hc hr hK hB hsc hl hμ
    U k (fun r => f r) hu (hfull c) hk hrow W (fun j => (hsupp j).2.1) htail F
  let pt := projIcc 0 T hT.le
  let z := fun j => (exists_unique_scalar_open_L2_restriction (g c) (W j)).choose (k c)
  let Z := fun j t => nativeSublevelLift (W j) ((F j).scalarL2 (z j) (pt (T - t)))
  have hmain := native_exhausted_laplacian_pairing (fun t => g (a + t)) T hT O Ω w Z
    v (fun t => f (a + t)) (u a) A (M₀.real univ) B hΩ hv hJ hslice hact hs hB hlim
    (fun j t _ => hz j t) (fun j => hp j (z j))
  have hL (r : ℝ) : laplacian (LeviCivita (g r)) (g r) (u r) = ΔG (g r) (u r) :=
    funext (laplacian_levi_eq _ (u r).contMDiff)
  obtain ⟨hproj, hq, _, _, h0, hac, hder, _, hy⟩ := hmain
  simp only [v, add_zero, hL] at h0 hac hder hy
  exact ⟨hproj, hq, h0, hac, hder, hy⟩

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_core_laplacian_pairing))

end DifferentialGeometry.PDE.RicciFlow
end
