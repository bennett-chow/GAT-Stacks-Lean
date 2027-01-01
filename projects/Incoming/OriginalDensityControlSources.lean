/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDensityControl
import OriginalGradientRealizationSources
import OriginalForwardGradientPairSources

/-! # Application to the original proper weighted row -/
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
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

open DifferentialGeometry.Integral.DivergenceTheorem

open DifferentialGeometry.Geometry.Connection

/-- The canonical construction supplies the operator and every adjoint test.
Only geometric and scalar estimates remain in the compact heat trial. -/
def originalCompactRowCommutationContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  IsSolutionOn S →
  ∀ (k : ℝ → C^∞⟮I, M; ℝ⟯),
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k p.1 p.2) (D.regular ×ˢ (univ : Set M)) →
    (∀ t ∈ D.regular, ∀ x, 0 < k t x) →
    (∀ t ∈ D.regular, ∀ x,
      HasDerivAt (fun s => k s x)
        (-ΔG (S.family.metric t) (k t) x + metricScalarAt (S.family.metric t) x * k t x) t) →
    ∀ (c T : ℝ), 0 < T → (∀ r ∈ Icc (0 : ℝ) T, c - r ∈ D.regular) →
    Integrable (k c) (riemannianVolumeMeasure I M (S.family.metric c)) →
    (∫ x, k c x ∂riemannianVolumeMeasure I M (S.family.metric c)) ≤ 1 →
    nativeProperCompactRow S k c T

private def trialStatement {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (k : ℝ → C^∞⟮I, M; ℝ⟯) (c T : ℝ) : Prop :=
  let g := S.family.metric
  let μ := fun t => riemannianVolumeMeasure I M (g t)
  let q := g c
  let Test := {Z : (∀ x : M, TangentSpace I x) //
    @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)) ∧
    ∀ᵐ x ∂riemannianVolumeMeasure I M q, q.inner x (Z x) (Z x) ≤ 1}
  ∀ w : Lp ℝ 2 (riemannianVolumeMeasure I M q),
    (w =ᵐ[riemannianVolumeMeasure I M q] (fun x => Real.sqrt (k c x))) →
    let P := fun Z : Test => (exists_unique_native_weighted_source_map q Z.val
      Z.property.1 Z.property.2).choose w
    ∀ W : Test → ℝ → ∀ x : M, TangentSpace I x,
      (∀ Z : Test,
        ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
          (fun p : ℝ × M => (⟨p.2, W Z p.1 p.2⟩ : TangentBundle I M)) (Ioo (0 : ℝ) T ×ˢ univ) ∧
        nativeExactPairRate g c T (W Z) ∧
        let X := fun t x => (k t x)⁻¹ • W Z (c - t) x
        nativeLocalCovectorTrace g k c X Z.val ∧
        ∀ t ∈ Ioo (c - T) c, ∀ x : M, (g t).inner x (X t x) (X t x) ≤ 1 ∧
          (g t).inner x (W Z (c - t) x) (W Z (c - t) x) ≤ k t x ^ 2) →
      ∀ r ∈ Ioo (0 : ℝ) T,
        let s := c - r
        ∀ F : TensorL2 1 0 (g s) →L[ℝ] TensorL2 1 0 q, ‖F‖ ≤ 1 →
        ∀ hs : ContMDiff I 𝓘(ℝ) ∞ (fun x => Real.sqrt (k s x)),
        (∀ Z : Test, ∃ A : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯,
          (∀ x, A x = W Z r x) ∧
          ∀ (h : C^∞⟮I, M; ℝ⟯) (hh : HasCompactSupport h),
            let a := fun x => k s x * h x * rowAdjointDivergence (g s) (k s) A x
            let v := weightedGradientInput (g s) (k s) hs h hh
            let p := fun x => k s x * (g s).inner x ((k s x)⁻¹ • A x) (gradFun (g s) h x)
            Integrable a (μ s) ∧ ⟪P Z, F v⟫_ℝ = (∫ x, p x ∂μ s) ∧
              (∫ x, p x ∂μ s) = -(∫ x, a x ∂μ s)) →
        ∀ (h : C^∞⟮I, M; ℝ⟯) (hh : HasCompactSupport h) (u : ℝ → C^∞⟮I, M; ℝ⟯),
          nativeCompactHeatTrial S k s c h u →
          let Y := F (weightedGradientInput (g s) (k s) hs h hh)
          let B := fun x => gradFun q (u c) x
          let e := fun x => k c x * normGradSqFun q (u c) x
          compactVectorRealization q Y (fun x => Real.sqrt (k c x) • B x) ∧
          Integrable e (μ c) ∧ ‖Y‖ ^ 2 = (∫ x, e x ∂μ c) ∧
          (∫ x, e x ∂μ c) ≤ (∫ x, k s x * normGradSqFun (g s) h x ∂μ s) ∧
          ∀ Z : Test, ∃ A : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯,
            (∀ x, A x = W Z r x) ∧
            let d := rowAdjointDivergence (g s) (k s) A
            let f := fun x => k c x * q.inner x (Z.val x) (B x)
            let a := fun x => k s x * h x * d x
            Integrable f (μ c) ∧ Integrable a (μ s) ∧
            (∫ x, f x ∂μ c) = ⟪P Z, Y⟫_ℝ ∧ ⟪P Z, Y⟫_ℝ = -(∫ x, a x ∂μ s)

private theorem trial_application {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (k : ℝ → C^∞⟮I, M; ℝ⟯) (c T : ℝ)
    (hk : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    (hp : ∀ t ∈ D.regular, ∀ x, 0 < k t x)
    (hr : ∀ r ∈ Icc (0 : ℝ) T, c - r ∈ D.regular) :
    trialStatement S k c T := by
  unfold trialStatement
  intro g μ q Test w hw P W hW r hrt s F hn hs hsource h hh u ht
  rcases ht with ⟨K, V, N, M₀, hK, hV, hN, hm, U, ho, hj, hU, hu, hd, hmass, hb, hcurv, hvol,
    hL, hlap, hval, hgrad, hact⟩
  intro Y B e
  have hsc : s < c := sub_lt_self _ hrt.1
  have hcs : c - T < s := sub_lt_sub_left hrt.2 _
  have hreg : s ∈ D.regular := hr r (Ioo_subset_Icc_self hrt)
  have hsub : Ioo s c ⊆ Ioo (c - T) c := fun _ ht => ⟨hcs.trans ht.1, ht.2⟩
  have hrow (t : ℝ) (ht : t ∈ Ioc s c) :
      (∀ x, 0 < k t x) ∧ (∫ x, k t x ∂μ t) = 1 :=
    ⟨hp t (hj (hU ht)), hmass t ht⟩
  have hks := hk.mono (Set.prod_mono hj (Subset.rfl : (univ : Set M) ⊆ univ))
  have htarg (Z : Test) :
      ⟪P Z, Y⟫_ℝ = ∫ x, k s x * (g s).inner x ((k s x)⁻¹ • W Z (c - s) x)
        (gradFun (g s) h x) ∂μ s := by
    obtain ⟨A, hA, ha⟩ := hsource Z
    refine (ha h hh).2.1.trans ?_
    apply integral_congr_ae
    filter_upwards with x
    rw [hA x, show c - s = r from sub_sub_cancel c r]
  have hc := native_compact_commutation S hS c T s K V N M₀ hcs hsc hreg hK hV hN hm
    U ho hj hU h k u hh hks hu hd hrow hcurv hvol hL hlap hval hgrad hact (hp s hreg)
    hs w hw F hn (fun Z => ⟨W Z, (hW Z).1, (hW Z).2.1,
      fun t h' x => ((hW Z).2.2.2 t (hsub h') x).1, (hW Z).2.2.1,
      fun t h' x => ((hW Z).2.2.2 t (hsub h') x).2.trans (hb t h' x), htarg Z⟩)
  refine ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, fun Z => ?_⟩
  obtain ⟨A, hA, ha⟩ := hsource Z
  obtain ⟨hi, _, he⟩ := native_compact_transport S hS c T (W Z) (hW Z).1 (hW Z).2.1
    s K V N M₀ hcs hsc hreg hK hV hN hm U ho hj hU h k u Z.val hh hks hu hd hrow
    (fun t h' x => ((hW Z).2.2.2 t (hsub h') x).1) Z.property.1 Z.property.2 (hW Z).2.2.1
    hcurv hvol (fun t h' x => ((hW Z).2.2.2 t (hsub h') x).2.trans (hb t h' x))
    hL hlap hval hgrad hact
  refine ⟨A, hA, hi, (ha h hh).1, he.trans ?_, (ha h hh).2.1.trans (ha h hh).2.2⟩
  refine Eq.trans ?_ (htarg Z).symm
  apply integral_congr_ae
  filter_upwards with x
  rw [map_smul, smul_apply, smul_eq_mul, mul_inv_cancel_left₀ (hp s hreg x).ne']
  exact (inner_gradFun_right (g s) h x (W Z (c - s) x)).symm

set_option maxHeartbeats 4800000 in
-- Reducing the original nested adjoint and extension witnesses exceeded 800000 at whnf.
/-- The same family supplies the matching Hodge and divergence pairings for all compact
scalar evolutions with the specified proper-time estimates. -/
theorem original_compact_row_commutation {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : originalCompactRowCommutationContract S := by
  intro hS k hk hp hd c T hT hr hi hm
  obtain ⟨ht, hw, h⟩ := MovingForcingConsumers.original_unit_sources_forward_gradient_pair
    S hS k hk hp hd (isCompact_empty : IsCompact (∅ : Set M)) ⊥ (by simp) hT hr hi hm
  -- Project past the 57 chart and forcing clauses to the original global witnesses.
  have hc := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have ha := hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨hchart, _, _, _, _, hambient, haction, hphysical, hterminal, _, _, _, _, _, _, _, _,
    _, hweak, hext, hgrad⟩ := ha
  unfold nativeProperCompactRow
  intro g μ q Test
  let W := fun Z : Test => (hambient Z).choose
  let w := hweak.choose
  have hrow (Z : Test) :
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
        (fun p : ℝ × M => (⟨p.2, W Z p.1 p.2⟩ : TangentBundle I M)) (Ioo (0 : ℝ) T ×ˢ univ) ∧
      nativeExactPairRate g c T (W Z) ∧
      let X := fun t x => (k t x)⁻¹ • W Z (c - t) x
      nativeLocalCovectorTrace g k c X Z.val ∧
      ∀ t ∈ Ioo (c - T) c, ∀ x : M, (g t).inner x (X t x) (X t x) ≤ 1 ∧
        (g t).inner x (W Z (c - t) x) (W Z (c - t) x) ≤ k t x ^ 2 := by
    have hy := (hambient Z).choose_spec
    have he := native_density_control S k c T hr hp hd (W Z) hy.2.2.1 hy.2.2.2
    refine ⟨hy.1, he.1, ?_, he.2⟩
    intro V _ β hβ hβc
    exact (hterminal V Z β hβ hβc).2.2
  refine ⟨w, hweak.choose_spec.1, W, ?_, ?_⟩
  · intro Z X en source
    refine ⟨(hrow Z).1, (hambient Z).choose_spec.2.2.1, (hrow Z).2.2.1, ?_⟩
    intro s hs m
    have he := hphysical Z s hs
    exact ⟨fun x => ((hrow Z).2.2.2 s hs x).1, he.1, he.2.2⟩
  intro r hrt s
  let t : Icc (0 : ℝ) T := ⟨r, Ioo_subset_Icc_self hrt⟩
  let F := (hext t hrt).choose
  have hn : ‖F‖ ≤ 1 := (hext t hrt).choose_spec.1.1
  obtain ⟨hs, hpairs⟩ := hgrad t hrt
  refine ⟨F, hn, hs, trial_application S hS k c T hk hp hr w hweak.choose_spec.1
    W hrow r hrt F hn hs ?_⟩
  intro Z
  obtain ⟨A, he, hA⟩ := hpairs Z
  refine ⟨A, he, ?_⟩
  intro h hh a v p
  exact ⟨(hA h hh).2.1, (hA h hh).2.2⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms
  original_compact_row_commutation))

end DifferentialGeometry.PDE.RicciFlow
end
