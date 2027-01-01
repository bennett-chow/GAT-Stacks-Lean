/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Riemannian.FramedSquaredDistanceEndpoint
import DifferentialGeometry.Geometry.Connection.LeviCivita.Defs
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
import DifferentialGeometry.Geometry.Connection.Connector
import HarmonicMaps.Geometry.Connection.FamilyChainRule

/-! # Differentiating the actual short logarithm

An open-slice gradient identity is proved before covariant differentiation.
The moving-endpoint formula retains the same branch and fixed-fiber derivative.
A separate normal window at the frozen target remains explicit.
Source: Chow--Jiang--Naber, Chapter4, moving_log_chain, V184.
-/
noncomputable section
open Bundle Filter Function Manifold Set DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

open Exponential DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- The independently supplied logarithm of a full raw normal window agrees
with the negative frozen-target squared-distance gradient as a germ. The
normal window at the frozen target is explicit, even when it lies outside
the center set of the supplied diagonal branch. -/
theorem log_eq_neg_squaredDistance_grad_eventually_of_raw_normal_window
    (g : SmoothRiemannianMetric I M) {U : Set M} {R : ℝ} (hR : 0 < R)
    (Φ : PartialDiffeomorph I.tangent (I.prod I) (TangentBundle I M) (M × M) ∞)
    (hsource : Φ.source =
      {v | v.proj ∈ U ∧ Real.sqrt (g.inner v.proj v.snd v.snd) < R})
    (htarget : Φ.target =
      {b | b.1 ∈ U ∧ riemannianEDistOf g b.1 b.2 < ENNReal.ofReal R})
    (hforward : ∀ v ∈ Φ.source,
      Φ v = (v.proj, expMap (I := I) g v.proj v.snd))
    (L : (x : M) → M → TangentSpace I x)
    (htotal : ∀ b ∈ Φ.target,
      (⟨b.1, L b.1 b.2⟩ : TangentBundle I M) = Φ.symm b)
    (p : M)
    (hinjp : InjOn (framedExpMap g p) (Metric.ball (0 : E) R))
    (hlocp : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (framedExpMap g p) (Metric.ball (0 : E) R))
    {q : M} (hq : (q, p) ∈ Φ.target) :
    ∀ᶠ x in 𝓝 q,
      L x p = -gradFun g
        (fun a => (1 / 2 : ℝ) * (riemannianEDistOf g p a).toReal ^ 2) x := by
  have hopen : IsOpen {x : M | (x, p) ∈ Φ.target} :=
    Φ.open_target.preimage (continuous_id.prodMk continuous_const)
  filter_upwards [hopen.mem_nhds hq] with x hx
  have hpair : x ∈ U ∧ riemannianEDistOf g x p < ENNReal.ofReal R := by
    simpa only [htarget, Set.mem_ofPred_eq] using hx
  have hxp : x ∈ riemannianBallOf g p R := by
    change riemannianEDistOf g p x < ENNReal.ofReal R
    rw [riemannianEDistOf_comm g p x]
    exact hpair.2
  have hLsource : (⟨x, L x p⟩ : TangentBundle I M) ∈ Φ.source := by
    rw [htotal (x, p) hx]
    exact Φ.map_target hx
  have hshort : Real.sqrt (g.inner x (L x p) (L x p)) < R := by
    have h := hLsource
    rw [hsource] at h
    exact h.2
  have hend : expMap (I := I) g x (L x p) = p := by
    have hright : Φ (⟨x, L x p⟩ : TangentBundle I M) = (x, p) := by
      rw [htotal (x, p) hx]
      exact Φ.right_inv hx
    exact congrArg Prod.snd ((hforward _ hLsource).symm.trans hright)
  have hinjx : InjOn (expMap (I := I) g x)
      {v : TangentSpace I x | Real.sqrt (g.inner x v v) < R} := by
    intro v hv w hw hvw
    have hvsource : (⟨x, v⟩ : TangentBundle I M) ∈ Φ.source :=
      hsource.symm ▸ ⟨hpair.1, hv⟩
    have hwsource : (⟨x, w⟩ : TangentBundle I M) ∈ Φ.source :=
      hsource.symm ▸ ⟨hpair.1, hw⟩
    apply TotalSpace.mk_injective (F := E) x
    apply Φ.injOn hvsource hwsource
    rw [hforward _ hvsource, hforward _ hwsource, hvw]
  have hgrad := gradient_squaredDistance_eq_neg_of_framedExpMap_eq
    g p hR hinjp hlocp hxp hinjx (L x p) hshort hend
  simpa only [neg_neg] using (congrArg Neg.neg hgrad).symm

/-- The actual normal-window inverse laws supply joint smoothness of the
SAME logarithm family and imply its frozen-target covariant derivative
identity. No smoothness or derivative formula for the logarithm is a premise. -/
theorem covDeriv_log_eq_neg_covDeriv_squaredDistance_grad_of_raw_normal_window
    (g : SmoothRiemannianMetric I M) {U : Set M} {R : ℝ} (hR : 0 < R)
    (Φ : PartialDiffeomorph I.tangent (I.prod I) (TangentBundle I M) (M × M) ∞)
    (hsource : Φ.source =
      {v | v.proj ∈ U ∧ Real.sqrt (g.inner v.proj v.snd v.snd) < R})
    (htarget : Φ.target =
      {b | b.1 ∈ U ∧ riemannianEDistOf g b.1 b.2 < ENNReal.ofReal R})
    (hforward : ∀ v ∈ Φ.source,
      Φ v = (v.proj, expMap (I := I) g v.proj v.snd))
    (L : (x : M) → M → TangentSpace I x)
    (htotal : ∀ b ∈ Φ.target,
      (⟨b.1, L b.1 b.2⟩ : TangentBundle I M) = Φ.symm b)
    (p : M)
    (hinjp : InjOn (framedExpMap g p) (Metric.ball (0 : E) R))
    (hlocp : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (framedExpMap g p) (Metric.ball (0 : E) R))
    {q : M} (hq : (q, p) ∈ Φ.target) :
    (LeviCivita (I := I) g).toFun (fun x => L x p) q =
      -(LeviCivita (I := I) g).toFun
        (fun x => gradFun g
          (fun a => (1 / 2 : ℝ) * (riemannianEDistOf g p a).toReal ^ 2) x) q := by
  let G : (x : M) → TangentSpace I x := fun x => gradFun g
    (fun a => (1 / 2 : ℝ) * (riemannianEDistOf g p a).toReal ^ 2) x
  have hgerm : ∀ᶠ x in 𝓝 q, L x p = -G x :=
    log_eq_neg_squaredDistance_grad_eventually_of_raw_normal_window
      g hR Φ hsource htarget hforward L htotal p hinjp hlocp hq
  have hsmooth : ContMDiffOn (I.prod I) I.tangent ∞
      (fun b : M × M => (⟨b.1, L b.1 b.2⟩ : TangentBundle I M)) Φ.target :=
    Φ.symm.contMDiffOn.congr htotal
  have hpairdiff : MDifferentiableAt (I.prod I) I.tangent
      (fun b : M × M => (⟨b.1, L b.1 b.2⟩ : TangentBundle I M)) (q, p) :=
    ((hsmooth (q, p) hq).contMDiffAt (Φ.open_target.mem_nhds hq)).mdifferentiableAt
      (by simp)
  have hLdiff : MDifferentiableAt I I.tangent
      (fun x => (⟨x, L x p⟩ : TangentBundle I M)) q :=
    hpairdiff.comp q (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  have hGdiff : MDifferentiableAt I I.tangent
      (fun x => (⟨x, G x⟩ : TangentBundle I M)) q := by
    apply (mdifferentiableAt_neg_section hLdiff).congr_of_eventuallyEq
    filter_upwards [hgerm] with x hx
    change (⟨x, G x⟩ : TangentBundle I M) = ⟨x, -(L x p)⟩
    rw [hx, neg_neg]
  have hcov :=
    (LeviCivita (I := I) g).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      hLdiff (mdifferentiableAt_neg_section hGdiff) Filter.univ_mem hgerm
  have hneg : (fun x => -G x) = (-1 : ℝ) • G := by
    funext x
    simp only [Pi.smul_apply, neg_one_smul]
  change (LeviCivita (I := I) g).toFun (fun x => L x p) q =
    -(LeviCivita (I := I) g).toFun G q
  calc
    (LeviCivita (I := I) g).toFun (fun x => L x p) q =
        (LeviCivita (I := I) g).toFun (fun x => -G x) q := hcov
    _ = (LeviCivita (I := I) g).toFun ((-1 : ℝ) • G) q := by rw [hneg]
    _ = (-1 : ℝ) • (LeviCivita (I := I) g).toFun G q :=
      (LeviCivita (I := I) g).isCovariantDerivativeOnUniv.smul_const (-1) hGdiff
    _ = -(LeviCivita (I := I) g).toFun G q := neg_one_smul ℝ _

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end

noncomputable section
open Bundle Filter Function Manifold Set DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

open Exponential DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- Covariant differentiation of the actual short logarithm separates the
frozen-target Hessian and the fixed-fiber derivative in the moving endpoint. -/
theorem covDeriv_log_comp_of_raw_normal_window
    (g : SmoothRiemannianMetric I M) {U : Set M} {R : ℝ} (hR : 0 < R)
    (Φ : PartialDiffeomorph I.tangent (I.prod I) (TangentBundle I M) (M × M) ∞)
    (hsource : Φ.source =
      {v | v.proj ∈ U ∧ Real.sqrt (g.inner v.proj v.snd v.snd) < R})
    (htarget : Φ.target =
      {b | b.1 ∈ U ∧ riemannianEDistOf g b.1 b.2 < ENNReal.ofReal R})
    (hforward : ∀ v ∈ Φ.source,
      Φ v = (v.proj, expMap (I := I) g v.proj v.snd))
    (L : (x : M) → M → TangentSpace I x)
    (htotal : ∀ b ∈ Φ.target,
      (⟨b.1, L b.1 b.2⟩ : TangentBundle I M) = Φ.symm b)
    (P : M → M) {q : M}
    (hP : MDifferentiableAt I I P q)
    (hinjp : InjOn (framedExpMap g (P q)) (Metric.ball (0 : E) R))
    (hlocp : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (framedExpMap g (P q)) (Metric.ball (0 : E) R))
    (hq : (q, P q) ∈ Φ.target) (X : TangentSpace I q) :
    (LeviCivita (I := I) g) (fun x => L x (P x)) q X =
      -((LeviCivita (I := I) g)
        (fun x => gradFun g
          (fun a => (1 / 2 : ℝ) * (riemannianEDistOf g (P q) a).toReal ^ 2) x) q X) +
        mvfderiv I (L q) (P q) (mfderiv I I P q X) := by
  have hsmooth : ContMDiffOn (I.prod I) I.tangent ∞
      (fun b : M × M => (⟨b.1, L b.1 b.2⟩ : TangentBundle I M)) Φ.target :=
    Φ.symm.contMDiffOn.congr htotal
  have hpairdiff : MDifferentiableAt (I.prod I) I.tangent
      (fun b : M × M => (⟨b.1, L b.1 b.2⟩ : TangentBundle I M)) (q, P q) :=
    ((hsmooth (q, P q) hq).contMDiffAt (Φ.open_target.mem_nhds hq)).mdifferentiableAt
      (by simp)
  have hc := (LeviCivita (I := I) g).apply_comp_family L hpairdiff hP X
  have hf := covDeriv_log_eq_neg_covDeriv_squaredDistance_grad_of_raw_normal_window
    g hR Φ hsource htarget hforward L htotal (P q) hinjp hlocp hq
  rw [hf] at hc
  exact hc

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end
