/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativePhysicalHermitian
import OriginalKilledTestLimitSources
import OriginalHeatGradientClosureSources

/-! # Heat on the actual open sublevel -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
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

/-- Produce the same compact trial and sharp bound with its Hermitian
action from geometric data alone. -/
def nativeExhaustedHeatTrialContract {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) : Prop :=
  IsSolutionOn S →
  ∀ (k : ℝ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (s c K V M₀ B : ℝ), s < c → s ∈ D.regular →
    0 ≤ K → 0 ≤ V → 0 ≤ M₀ → 0 ≤ B →
    let g := S.family.metric
    let μ := fun t => riemannianVolumeMeasure 𝓘(ℝ, E) M (g t)
    (∀ t ∈ Ioc s c, (∫ x, k t x ∂μ t) = 1) →
    (∀ t ∈ Ioo s c, ∀ x, k t x ^ 2 ≤ M₀) →
    (∀ t ∈ Ioc s c, ∀ x, -K ≤ metricScalarAt (g t) x) →
    (∀ t ∈ Ioo s c, IsFiniteMeasure (μ t) ∧ (μ t).real univ ≤ V) →
    slabLogLaplacian S s (c - s) →
    (∀ a T : ℝ, s < a → 0 < T → a + T < c →
      ∃ L : C^∞⟮𝓘(ℝ, E), M; ℝ⟯, exceptionalSlabBounds S a T L) →
    nativeSublevelGeometry S s c →
    ∀ (h : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (u : ℝ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (U : Set ℝ), HasCompactSupport h →
    IsOpen U → U ⊆ D.regular → Ioc s c ⊆ U →
    ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc s c ×ˢ (univ : Set M)) →
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (U ×ˢ (univ : Set M)) →
    (∀ x, u s x = h x) → (∀ t ∈ Ioc s c, ∀ x, |u t x| ≤ B) →
    (∀ t ∈ U, ∀ x, HasDerivAt (fun r => u r x) (ΔG (g t) (u t) x) t) →
    nativeAmbientHeatAction S s c K V B u ∧
    nativeCompactHeatTrial S k s c h u ∧
    ∀ t ∈ Ioc s c, ∀ x, 2 * (t - s) * normGradSqFun (g t) (u t) x + u t x ^ 2 ≤ B ^ 2

local notation "II" => 𝓘(ℝ, E)
local notation "Sc" => C^∞⟮II, M; ℝ⟯

omit [SigmaCompactSpace M] in
private lemma shifted_data {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) {s c B : ℝ} (hsc : s < c)
    (u : ℝ → Sc)
    (hc : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc s c ×ˢ (univ : Set M)))
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod II) 𝓘(ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (Ioo s c ×ˢ (univ : Set M)))
    (hb : ∀ t ∈ Ioo s c, ∀ x, |u t x| ≤ B)
    (hd : ∀ t ∈ Ioo s c, ∀ x,
      HasDerivAt (fun r => u r x) (ΔG (S.family.metric t) (u t) x) t) :
    let v := fun r => u (s + r)
    nativeHeatComparisonPath S c (c - s) B (fun r => v r) ∧
    ContinuousOn (fun p : ℝ × M => v p.1 p.2) (Ico 0 (c - s) ×ˢ univ) ∧
    ∀ x, |v 0 x| ≤ B := by
  intro v
  have ht (r : ℝ) (h : r ∈ Ioo 0 (c - s)) : s + r ∈ Ioo s c :=
    ⟨lt_add_of_pos_right _ h.1, by linarith [h.2]⟩
  have hφ : ContMDiff (𝓘(ℝ, ℝ).prod II) (𝓘(ℝ, ℝ).prod II) ∞
      (fun p : ℝ × M => (s + p.1, p.2)) :=
    (contMDiff_const.add contMDiff_fst).prodMk contMDiff_snd
  refine ⟨⟨hf.comp hφ.contMDiffOn (fun p h => ⟨ht _ h.1, h.2⟩), ?_⟩, ?_, ?_⟩
  · refine fun r h => ⟨(v r).contMDiff, fun x => ⟨hb _ (ht r h) x, ?_⟩⟩
    have e : laplacian (LeviCivita (S.family.metric (s + r))) (S.family.metric (s + r))
        (v r) x = ΔG (S.family.metric (s + r)) (u (s + r)) x :=
      laplacian_levi_eq _ (v r).contMDiff x
    dsimp only
    rw [sub_sub_cancel, e]
    have h' := (hd _ (ht r h) x).scomp r ((hasDerivAt_id' r).const_add s)
    rw [one_smul] at h'
    exact h'
  · refine hc.comp hφ.continuous.continuousOn ?_
    exact fun p h => ⟨⟨le_add_of_nonneg_right h.1.1, by linarith [h.1.2]⟩, h.2⟩
  intro x
  have h : ContinuousOn (fun t => |u t x|) (Icc s c) :=
    (hc.comp (f := fun t => (t, x)) (continuous_id.prodMk continuous_const).continuousOn
      (fun _ ht' => ⟨ht', mem_univ _⟩)).abs
  have h' : Tendsto (fun t => |u t x|) (𝓝[>] s) (𝓝 |u s x|) := by
    rw [← nhdsWithin_Ioo_eq_nhdsGT hsc]
    exact (h s (left_mem_Icc.mpr hsc.le)).mono Ioo_subset_Icc_self
  unfold v
  rw [add_zero]
  apply le_of_tendsto h'
  filter_upwards [Ioo_mem_nhdsGT hsc] with t ht'
  exact hb t ht' x

private lemma ambient_action {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) (hS : IsSolutionOn S) {s c K V B : ℝ}
    (hsc : s < c) (hr : Icc s c ⊆ D.regular) (hk : 0 ≤ K) (hv : 0 ≤ V) (hb : 0 ≤ B)
    (hR : ∀ t ∈ Ioo s c, ∀ x, -K ≤ metricScalarAt (S.family.metric t) x)
    (hV : ∀ t ∈ Ioo s c, let μ := riemannianVolumeMeasure II M (S.family.metric t)
      IsFiniteMeasure μ ∧ μ.real univ ≤ V)
    (hG : nativeSublevelGeometry S s c)
    (u : ℝ → Sc)
    (hc : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc s c ×ˢ (univ : Set M)))
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod II) 𝓘(ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (Ioo s c ×ˢ (univ : Set M)))
    (hB : ∀ t ∈ Ioo s c, ∀ x, |u t x| ≤ B)
    (hd : ∀ t ∈ Ioo s c, ∀ x,
      HasDerivAt (fun r => u r x) (ΔG (S.family.metric t) (u t) x) t) :
    nativeAmbientHeatAction S s c K V B u := by
  obtain ⟨hK, hJ, ρ, l, W, he, hlog, hρ, hgeom⟩ := hG
  have hT : 0 < c - s := sub_pos.mpr hsc
  have hr' : Icc (c - (c - s)) c ⊆ D.regular := by rwa [sub_sub_cancel]
  let v := fun r => u (s + r)
  let O := fun j => (nativeStrictSublevel (ρ j) (l j) : Set M)
  let Ω := fun j => domain (ρ j) (l j)
  let g := S.family.metric
  let m := fun t => riemannianVolumeMeasure II M (g t)
  let C := fun t x => metricScalarAt (g t) x ^ 2 / 2 + tensorSq (g t) (ricciBilinear (g t)) x
  let ν := volume.restrict (Ioo 0 (c - s))
  have hO (j) : O j ⊆ Ω j := fun x hx => le_of_lt (show ρ j x < l j from hx)
  have hm : Monotone O := monotone_nat_of_le_succ fun j => (hO j).trans (hρ j).2.2
  have ht (r) (h : r ∈ Ioo 0 (c - s)) : s + r ∈ Ioo s c :=
    ⟨lt_add_of_pos_right _ h.1, by linarith [h.2]⟩
  have haux : ∀ᵐ r ∂ν, IsKahler (g (s + r)) ∧
      (∀ j, LeviNonnegative (g (s + r)) (ρ j) (l j)) ∧
      IsFiniteMeasure (m (s + r)) ∧ (m (s + r)).real univ ≤ V ∧
      Integrable (C (s + r)) (m (s + r)) ∧
      (∀ᵐ x ∂m (s + r), -K ≤ metricScalarAt (g (s + r)) x) ∧
      (∀ᵐ x ∂m (s + r), ∀ᶠ j in atTop, x ∈ Ω j) := by
    filter_upwards [hgeom, ae_restrict_mem measurableSet_Ioo] with r h hi
    refine ⟨hK _ (ht r hi), h.2.1, (hV _ (ht r hi)).1, (hV _ (ht r hi)).2, h.1,
      ae_of_all _ (hR _ (ht r hi)), ?_⟩
    filter_upwards [h.2.2] with x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp (show x ∈ ⋃ j, O j from he.symm ▸ hx)
    exact (eventually_ge_atTop j).mono fun i hi' => hO i (hm hi' hj)
  obtain ⟨hp, hc', hz⟩ := shifted_data S hsc u hc hf hB hd
  have hl := native_heat_hermitian_limit S hS c _ hT hr' ρ l (v 0) K V B hk hv hb
    (v 0).contMDiff.continuous.measurable hz hρ
  dsimp only at hl
  rw [sub_sub_cancel] at hl
  obtain ⟨U, hu, hact⟩ := hl haux hJ
  have hlim := native_killed_test_limit S hS c _ hT hr' ρ l B K U (fun r => v r)
    W hk hm he hlog hu hp hc'
  dsimp only at hlim
  rw [sub_sub_cancel] at hlim
  have ht' := hlim (fun r hi => hR _ (ht r hi))
  have ha := hact v ((ae_restrict_mem (μ := volume) measurableSet_Ioo).mono ht')
  intro b hbc a hab
  refine native_physical_hermitian S hS s c u (Ioo_subset_Icc_self.trans hr)
    hK hf b hbc a hab _ ?_
  exact ha (a - s) (b - s) (sub_pos.mpr hab.1)
    (by linarith [hab.2]) (by linarith [hbc.2])

/-- Obtain the compact trial and sharp estimate for the very same
ambient heat solution. Only the geometric data feed its action proof. -/
theorem native_exhausted_heat_trial {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeExhaustedHeatTrialContract S := by
  intro hS k s c K V M₀ B hsc hs hk hv hm hb g μ hmass hM hr hV hl he hG
    h u U hh ho hU hu hc hf hz hB hd
  have hsub := Ioo_subset_Ioc_self.trans hu
  have hreg : Icc s c ⊆ D.regular := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | h'
    · exact hs
    exact hU (hu ⟨h', ht.2⟩)
  have ha := ambient_action S hS hsc hreg hk hv hb
    (fun t ht => hr t (Ioo_subset_Ioc_self ht)) hV hG u hc
    (hf.mono (prod_mono hsub Subset.rfl)) (fun t ht => hB t (Ioo_subset_Ioc_self ht))
    (fun t ht => hd t (hsub ht))
  refine ⟨ha, native_compact_heat_trial S hS k s c K V M₀ B hsc hs hk hv hm hb
    hmass hM hr hV hl he (fun x => (ComplexManifold.canonicalRealTangentJ x).toLinearMap)
    (fun x => ComplexManifold.canonicalRealTangentJ_sq x) (fun t ht => (hG.1 t ht).1)
    h u U hh ho hU hu hc hf hz hB hd (fun b ht a ha' => (ha b ht a ha').1)⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_exhausted_heat_trial))


end DifferentialGeometry.PDE.RicciFlow
end
