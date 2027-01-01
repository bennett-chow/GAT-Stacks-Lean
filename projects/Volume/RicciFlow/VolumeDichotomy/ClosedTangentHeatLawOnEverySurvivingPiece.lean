/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentOrdinaryKernelMassOnPartialMap
import RicciFlow.VolumeDichotomy.ClosedHeatLawOnRestrictedEmbeddedDomains
import RicciFlow.VolumeDichotomy.ClosedOrdinaryKernelOnAmbientSlices

/-! # The ordinary heat law on every paired subset of the actual soliton map -/
noncomputable section
open Set Filter Function TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.Coordinates
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open DifferentialGeometry.PDE.RicciFlow.Entropy RicciFlow.Geometry RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] borelOf
private local instance {M : Type*} [TopologicalSpace M] (U : Opens M) : MeasurableSpace U := borel U
private local instance {M : Type*} [TopologicalSpace M] (U : Opens M) : BorelSpace U := ⟨rfl⟩
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

set_option maxHeartbeats 1500000 in
-- Both ambient slice measures depend on the original poles and membership proofs.
/-- Restrict the actual soliton transport to any source set and its literal image.
This permits disjointizing a cover while retaining the original transition laws. -/
theorem tangent_ordinary_kernel_law_on_every_surviving_piece {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    {W : ℝ} (hW : Tendsto P.unitNashAnchor atTop (𝓝 W))
    (dim : Module.finrank ℝ E = 4) {a b : ℝ} (hb : b ≤ 0)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (A B : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅)
    (W₀ : Opens A.lim.Carrier) [SigmaCompactSpace W₀] (W₁ : Opens B.lim.Carrier)
    {s t κ : ℝ} (prior : s < t) (neg : t < 0) (pos : 0 < κ) (upper : κ ≤ 1)
    {l u : ℝ} (ls : l < s) (su : κ * s < u) (band : Ioo l u ⊆ interior A.lim.times)
    (dst : Icc t (κ * t) ⊆ interior B.lim.times)
    (x : W₁) (U V : Opens W₀)
    (D : U ≃ₘ⟮𝓡 A.lim.dim, 𝓡 A.lim.dim⟯ V) :
    let R := restrictFamily P.poleRows (Ioo a b) none
    let hI : R.times.OrdConnected := (htimes none).symm ▸ ordConnected_Ioo
    let v := nonterminalDensity hI R.conjugate
    let f₀ (q : ℝ) (y : W₀) := -Real.log (pullFun A.lim id v (q,y.val)) -
      (Module.finrank ℝ E : ℝ)/2 * Real.log (4*Real.pi*(0-q))
    let f₁ (q : ℝ) (x : W₁) := -Real.log (pullFun B.lim id v (q,x.val)) -
      (Module.finrank ℝ E : ℝ)/2 * Real.log (4*Real.pi*(0-q))
    let I₀ := 𝓘(ℝ).prod (𝓡 A.lim.dim)
    let I₁ := 𝓘(ℝ).prod (𝓡 B.lim.dim)
    ∀ (Z : (p : ℝ × W₀) → TangentSpace I₀ p) (H : (p : ℝ × W₁) → TangentSpace I₁ p),
      ContMDiff I₀ I₀.tangent ∞ (fun p => (⟨p, Z p⟩ : TangentBundle I₀ (ℝ × W₀))) →
      ContMDiff I₁ I₁.tangent ∞ (fun p => (⟨p, H p⟩ : TangentBundle I₁ (ℝ × W₁))) →
      (∀ p, (Z p).1 = 1) → (∀ p, (H p).1 = 1) →
      (∀ q ∈ Icc s (κ * s), ∀ z, (Z (q,z)).2 =
        -gradientFun ((A.lim.metric q).restrictOpen W₀) (fun y => f₀ q y - W) z) →
      (∀ q ∈ Ioo t (κ * t), ∀ z, (H (q,z)).2 =
        -gradientFun ((B.lim.metric q).restrictOpen W₁) (f₁ q) z) →
      (∀ y : U, κ*s-s ∈ maximalIntegralCurveInterval Z (s,y.val)) →
      (∀ y : U, (D y).val = (maximalIntegralCurve Z (s,y.val) (κ*s-s)).2) →
      κ*t-t ∈ maximalIntegralCurveInterval H (t,x) →
      ∀ (hs : s ∈ A.lim.times) (hs' : κ*s ∈ A.lim.times)
        (ht : t ∈ B.lim.times) (ht' : κ*t ∈ B.lim.times),
      let e (y : U) := A.lim.slice ⟨s,hs⟩ y.val.val
      let j (y : V) := A.lim.slice ⟨κ*s,hs'⟩ y.val.val
      let x' := (maximalIntegralCurve H (t,x) (κ*t-t)).2
      let X := B.lim.toSpaceTime (x.val,⟨t,ht⟩)
      let Y := B.lim.toSpaceTime (x'.val,⟨κ*t,ht'⟩)
      let μ := R.flow.kernel ⟨s,A.lim.times_subset hs⟩ X.time prior.le X.point
      let ν := R.flow.kernel ⟨κ*s,A.lim.times_subset hs'⟩ Y.time
        (mul_lt_mul_of_pos_left prior pos).le Y.point
      ∀ C : Set U,
        (μ.restrict (e '' C)).map (fun y => (4*Real.pi*(t-s))^2 *
          R.flow.regularPartHeatKernel X ⟨_,y⟩) =
        (ν.restrict (j '' (D '' C))).map (fun z => (4*Real.pi*(κ*t-κ*s))^2 *
          R.flow.regularPartHeatKernel Y ⟨_,z⟩) := by
  intro R hI v f₀ f₁ I₀ I₁ Z H smZ smH clockZ clockH velZ velH survZ endpoints survH
    hs hs' ht ht' e j x' X Y μ ν C
  have mass := (P.tangent_ordinary_kernel_mass_on_partial_characteristic_map hε good hW dim hb
    htimes σ hσ A B W₀ W₁ prior neg pos upper ls su band dst x U V D
    Z H smZ smH clockZ clockH velZ velH survZ endpoints survH hs hs' ht ht').1
  have sn := prior.trans neg
  have sorder : s ≤ κ*s := by simpa only [one_mul] using mul_le_mul_of_nonpos_right upper sn.le
  have src : Icc s (κ * s) ⊆ interior A.lim.times :=
    fun q hq => band ⟨ls.trans_le hq.1,hq.2.trans_lt su⟩
  have potVel (q : ℝ) (hq : q ∈ Ioo s (κ * s)) (z : W₀) :
      (Z (q,z)).2 = -gradientFun ((A.lim.metric q).restrictOpen W₀) (f₀ q) z := by
    have sf := (P.tangent_regular_chart_gradient_soliton hε good hb htimes σ hσ A W₀
      (src (Ioo_subset_Icc_self hq))).1
    rw [velZ q (Ioo_subset_Icc_self hq),gradientFun_sub _ ((sf.mdifferentiable (by simp)) z)
      mdifferentiableAt_const,gradientFun_const,sub_zero]
  have past (q : ℝ) (hq : q ∈ R.times) : ∃ z ∈ R.times, z < q := by
    have win := (htimes none).le hq
    obtain ⟨z,haz,hzq⟩ := exists_between win.1
    exact ⟨z,(htimes none).ge ⟨haz,hzq.trans win.2⟩,hzq⟩
  have density (y : U) : R.flow.regularPartHeatKernel X ⟨_,e y⟩ =
      κ^2 * R.flow.regularPartHeatKernel Y ⟨_,j (D y)⟩ := by
    have eqn := P.tangent_ordinary_kernel_weight_on_two_maximal_characteristics hε good dim hb
      htimes σ hσ A B W₀ W₁ prior neg pos upper src dst y.val x Z H smZ smH clockZ clockH
      potVel velH
      (survZ y) survH
    simp only [B.lim.chartValue_of_mem _ ht',A.lim.chartValue_of_mem _ hs',
      B.lim.chartValue_of_mem _ ht,A.lim.chartValue_of_mem _ hs] at eqn
    change _ = κ^2 * R.flow.regularPartHeatKernel Y (A.lim.toSpaceTime ((D y).val.val,⟨κ*s,hs'⟩))
    rw [endpoints y]
    exact eqn.symm
  have oe : Topology.IsOpenEmbedding e := (A.lim.isOpenEmbedding_slice hs
    (isLeftAccumulationTime_of_leftOpen hI past (A.lim.times_subset hs))).comp
      (W₀.isOpen.isOpenEmbedding_subtypeVal.comp U.isOpen.isOpenEmbedding_subtypeVal)
  have oj : Topology.IsOpenEmbedding j := (A.lim.isOpenEmbedding_slice hs'
    (isLeftAccumulationTime_of_leftOpen hI past (A.lim.times_subset hs'))).comp
      (W₀.isOpen.isOpenEmbedding_subtypeVal.comp V.isOpen.isOpenEmbedding_subtypeVal)
  have me : MeasurableEmbedding e := oe.measurableEmbedding (mα := borel U)
  have mj : MeasurableEmbedding j := oj.measurableEmbedding (mα := borel V)
  apply closedHeatLaw_on_transported_chart_subsets μ ν e j D me mj
    D.toHomeomorph.toMeasurableEquiv.measurableEmbedding _ _
    (measurable_const.mul (closedSlice_measurable_ordinary_kernel hI past X _))
    (measurable_const.mul (closedSlice_measurable_ordinary_kernel hI past Y _)) mass _ C
  intro y
  change (4*Real.pi*(t-s))^2 * R.flow.regularPartHeatKernel X ⟨_,e y⟩ =
    (4*Real.pi*(κ*t-κ*s))^2 * R.flow.regularPartHeatKernel Y ⟨_,j (D y)⟩
  rw [density]
  ring

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
