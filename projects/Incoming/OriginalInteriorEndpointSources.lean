/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeInteriorEndpoint
import OriginalRotationTraceSources

/-! # Transport from arbitrary interior scalar slices -/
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

open DifferentialGeometry.Geometry DifferentialGeometry.Integral.DivergenceTheorem
local notation "Sc" => C^∞⟮II, M; ℝ⟯

local notation "PP" => ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
local notation "Vec" => Cₛ^∞⟮II; E, (fun p : M => TangentSpace II p)⟯

open DifferentialGeometry.Tensor.Coordinates

/-- For a bounded caloric path with bounded gradient, neither compact
support nor a source convergence rate is needed at the interior clock. -/
def nativeInteriorTransportContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ a T B K₀ d : ℝ, nativeVarianceGeometry S a T →
    let g := S.family.metric
    let μ := fun t => riemannianVolumeMeasure II M (g t)
    ∀ ρ, nativeFisherFamily S a T B K₀ d ρ →
    ∀ (r b c : ℝ), a < r → r < b → b < c → c < T →
    ∀ (u : ℝ → Sc), nativeInteriorHeat S r T u →
    (∃ N : ℝ, 0 ≤ N ∧ ∀ t ∈ Ioo r T, ∀ x, |u t x| ≤ N) →
    ∀ C : ℝ, 0 ≤ C → (∀ t ∈ Ioc b c, ∀ x, normGradSqFun (g t) (u t) x ≤ C ^ 2) →
    ∀ (W : ℝ → ∀ x : M, TangentSpace II x) (Z : ∀ x : M, TangentSpace II x),
    let X := fun t x => (ρ t x)⁻¹ • W (c - t) x
    ContMDiffOn PP (ModelWithCorners.prod II II) ∞
      (fun p : ℝ × M => (⟨p.2, W p.1 p.2⟩ : TangentBundle II M))
        (Ioo (0 : ℝ) (c - b) ×ˢ univ) →
    nativeExactPairRate g c (c - b) W → nativeLocalCovectorTrace g ρ c X Z →
    (∀ t ∈ Ioo b c, ∀ x, (g t).inner x (X t x) (X t x) ≤ 1 ∧
      (g t).inner x (W (c - t) x) (W (c - t) x) ≤ ρ t x ^ 2) →
    @Measurable M (TangentBundle II M) (borel M) (borel (TangentBundle II M))
      (fun x => (⟨x, Z x⟩ : TangentBundle II M)) →
    (∀ᵐ x ∂μ c, (g c).inner x (Z x) (Z x) ≤ 1) →
    let P := fun t x => mfderiv II 𝓘(ℝ) (u t) x (W (c - t) x)
    let F := fun x => ρ c x * (g c).inner x (Z x) (gradFun (g c) (u c) x)
    ∀ s ∈ Ioo b c, Integrable (P s) (μ s) ∧ Integrable F (μ c) ∧
      (∫ x, P s x ∂μ s) = ∫ x, F x ∂μ c

open private ambient_action from OriginalExhaustedHeatTrialSources

private lemma interior_real_action {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) (hS : IsSolutionOn S)
    {a T r b c : ℝ} (hg : nativeVarianceGeometry S a T) (ha : a < r)
    (hb : r < b) (hbc : b < c) (hc : c < T)
    {u : ℝ → Sc} (hu : nativeInteriorHeat S r T u)
    {N C : ℝ} (hn : 0 ≤ N) (hN : ∀ t ∈ Ioo r T, ∀ x, |u t x| ≤ N)
    (hq : ∀ t ∈ Ioc b c, ∀ x, normGradSqFun (S.family.metric t) (u t) x ≤ C ^ 2)
    (s t : ℝ) (hs : b < s) (hst : s < t) (ht : t < c) :
    slabAction S s (t - s) (fun v => frobeniusSqGradVector (S.family.metric v)
      (fun x => gradFun (S.family.metric v) (u v) x)) := by
  have hsub : Icc b c ⊆ Ioo r T := fun _ h => ⟨hb.trans_le h.1, h.2.trans_lt hc⟩
  have ho := Ioo_subset_Icc_self.trans hsub
  have hreg : Icc b c ⊆ D.regular := hsub.trans ((Ioo_subset_Ioo_left ha.le).trans hg.1)
  have hr := Ioo_subset_Icc_self.trans hreg
  obtain ⟨hL, _, _, K, hk, hR⟩ := hg.2 b c (ha.trans hb) hbc hc
  obtain ⟨_, _, _, V, _, _, hV, _⟩ := hL.2.2
  have hm (v) (h : v ∈ Icc b c) :
      let m := riemannianVolumeMeasure II M (S.family.metric v)
      IsFiniteMeasure m ∧ m.real univ ≤ max V 0 :=
    ⟨(hV v h).1, (hV v h).2.1.trans (le_max_left _ _)⟩
  have hf := hu.1.mono (prod_mono ho (Subset.rfl (s := (univ : Set M))))
  have he := fun v (h : v ∈ Ioo b c) => hu.2 v (ho h)
  have hA := ambient_action S hS hbc hreg hk (le_max_right V 0) hn
    hR (fun v h => hm v (Ioo_subset_Icc_self h)) (native_log_sublevels S b c hL) u
    (hu.1.continuousOn.mono (prod_mono hsub Subset.rfl)) hf
    (fun v h => hN v (ho h)) he
  let D' : RealTimeInterval :=
    { D with
      regular := Ioo b c
      regular_subset := hr.trans D.regular_subset
      regular_isOpen := isOpen_Ioo
      regular_mem_nhds := fun h => D.regular_mem_nhds (hr h) }
  let S' := S.timeRestrict D'
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hS' : IsSolutionOn S' := isSolutionOn_timeRestrict hS (D' := D') Subset.rfl hr
  have hi (v) (h : v ∈ Icc 0 (t - s)) : s + v ∈ Ioo b c :=
    ⟨hs.trans_le (le_add_of_nonneg_right h.1), by linarith only [h.2, ht]⟩
  have hcur := fun v (h : v ∈ Icc 0 (t - s)) => hR _ (hi v h)
  have hvol : slabVolumeBound S' s (t - s) (max V 0) :=
    fun v h => hm _ (Ioo_subset_Icc_self (hi v h))
  obtain ⟨L, hl⟩ := (hg.2 s t ((ha.trans hb).trans hs) hst (ht.trans hc)).2.2.1
  have hqi := (native_scalar_action S' hS' s (t - s) K (max V 0) N 0 (sub_pos.mpr hst) hk hn
    le_rfl hi hcur hvol L hl u hf (fun v h => hN _ (ho (hi v h))) (by
      intro v h x
      rw [(he _ (hi v h) x).deriv]
      exact abs_nonpos_iff.mpr (sub_eq_zero.mpr rfl))).1
  refine (native_exceptional_hessian S' hS' s (t - s) K (sub_pos.mpr hst) hk hi hcur u
    (fun x => (ComplexManifold.canonicalRealTangentJ x).toLinearMap)
    (fun x => ComplexManifold.canonicalRealTangentJ_sq x)
    (fun v h => (hL.1 v h).1) hf he ?_ hqi (hA t ⟨hs.trans hst, ht⟩ s ⟨hs, hst⟩).1 L hl).1
  simp only [add_zero]
  have hs' : s ∈ Ioo b c := ⟨hs, hst.trans ht⟩
  let m := riemannianVolumeMeasure II M (S.family.metric s)
  have : IsFiniteMeasure m := (hm s (Ioo_subset_Icc_self hs')).1
  have hQ := (normGradSqFun_contMDiff (S.family.metric s) (u s).contMDiff).continuous
  refine (integrable_const (μ := m) (C ^ 2)).mono' hQ.aestronglyMeasurable ?_
  filter_upwards with x
  change ‖normGradSqFun (S.family.metric s) (u s) x‖ ≤ C ^ 2
  have hn' : 0 ≤ normGradSqFun (S.family.metric s) (u s) x :=
    metric_inner_self_nonneg (S.family.metric s) x _
  rw [Real.norm_eq_abs, abs_of_nonneg hn']
  exact hq s (Ioo_subset_Ioc_self hs') x

/-- Integrate first on the proper interior, then identify the endpoint.
The auxiliary bounds disappear from the pairing identity. -/
theorem native_interior_transport {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeInteriorTransportContract S := by
  intro hS a T B K₀ d hg g μ ρ hf r b c ha hb hbc hc u hu hN C hC hq W Z X hw hr
    htr hx hz hn P F
  obtain ⟨N, hN₀, hN⟩ := hN
  have ho : Ioo r T ⊆ Ioo a T := Ioo_subset_Ioo_left ha.le
  have hi : Ioc b c ⊆ Ioo r T := fun _ h => ⟨hb.trans h.1, h.2.trans_lt hc⟩
  have hp (t) (ht : t ∈ Ioc b c) :
      (∀ x, 0 < ρ t x) ∧ (∫ x, ρ t x ∂μ t) = 1 := by
    have h := hf.2.1 t (ho (hi ht))
    exact ⟨fun x => (h.2 x).1.1, h.1⟩
  refine native_interior_endpoint S hS b c hbc (Ioo r T) isOpen_Ioo (ho.trans hg.1) hi
    ρ u W Z (hf.1.mono (prod_mono ho Subset.rfl)) hu.1 hw hp C hC hq
    (fun t h x => (hx t h x).1) hz hn htr ?_
  intro s t hs hst ht
  have hsub : Ioo b c ⊆ Ioo r T := Ioo_subset_Ioc_self.trans hi
  have htime (v) (hv : v ∈ Icc 0 (t - s)) : s + v ∈ Ioo b c :=
    ⟨hs.trans_le (le_add_of_nonneg_right hv.1), by linarith only [hv.2, ht]⟩
  have hrow := (hf.2.2 b c (ha.trans hb) hbc hc).1
  let K := K₀ / (T - c) ^ d
  have hm (v) (h : v ∈ Ioo b c) : IsFiniteMeasure (μ v) ∧ ∀ x, ρ v x ≤ K := by
    have hv := hrow.2.2.1 (c - v) ⟨(sub_pos.mpr h.2).le, (sub_lt_sub_left h.1 c).le⟩
    dsimp only at hv
    rw [sub_sub_cancel] at hv
    exact ⟨hv.1, fun x => (hv.2.2 x).1⟩
  have hy (v) (h : v ∈ Ioo b c) (x) :
      (g v).inner x (W (c - v) x) (W (c - v) x) ≤ max (C ^ 2) (K ^ 2) :=
    (hx v h x).2.trans ((pow_le_pow_left₀ ((hp v (Ioo_subset_Ioc_self h)).1 x).le
      ((hm v h).2 x) 2).trans (le_max_right _ _))
  have hA := interior_real_action S hS hg ha hb hbc hc hu hN₀ hN hq s t hs hst ht
  have hbal := native_exact_interior S hS c (c - b) W hw hr (Ioo b c) isOpen_Ioo
    (hsub.trans (ho.trans hg.1)) (by rw [sub_sub_cancel])
    u (hu.1.mono (prod_mono hsub Subset.rfl)) (fun v h => hu.2 v (hsub h))
    s (t - s) (max (C ^ 2) (K ^ 2)) (sub_pos.mpr hst)
    ((sq_nonneg _).trans (le_max_left _ _)) htime
    (hg.2 s t ((ha.trans hb).trans hs) hst (ht.trans hc)).2.1
    (fun v h => (hm _ (htime v h)).1)
    (fun v h x => (hq _ (Ioo_subset_Ioc_self (htime v h)) x).trans (le_max_left _ _))
    (fun v h => hy _ (htime v h)) hA
  rw [add_sub_cancel] at hbal
  exact ⟨hbal.1, hbal.2.2⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_interior_transport))

end DifferentialGeometry.PDE.RicciFlow
end
