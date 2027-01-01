/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Riemannian.IntrinsicAverageGraph
import HarmonicMaps.Geometry.Riemannian.IntrinsicAverageClosedSupport
import HarmonicMaps.Geometry.Riemannian.ExponentialDistance
import Mathlib.Topology.OpenPartialHomeomorph.Continuity

/-! # The full intrinsic update on a buffered graph patch

The fixed coarse center filter precedes all fine scales, weights and graphs.
Physical closed-support bounds derive both omitted zero germs and fine
active-center bounds. One local graph represents the full original update,
with its exact image, domains, coverage and partial-coverage recurrence.
Recursive assigned-plane coherence and integrated mass remain separate.

Source: Chow--Jiang--Naber, Chapter6,
c:reifenberg:intrinsic_full_graph_buffer, working revision V197.
-/

noncomputable section

open Bundle Manifold Set DifferentialGeometry Metric EuclideanGeometry Filter
open scoped Manifold ContDiff Topology ENNReal BigOperators NNReal

namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

open Exponential Variation VolumeComparison CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

local instance bufferedGraphNormedSpace (P : Submodule ℝ E) : NormedSpace ℝ P :=
  P.normedSpace
local instance bufferedGraphOrthogonalNormedSpace (P : Submodule ℝ E) :
    NormedSpace ℝ Pᗮ := Pᗮ.normedSpace

open Classical in
/-- A fixed coarse subfamily produces one graph for the same full intrinsic
update. The physical closed-support buffer derives the subfamily germs, without
assuming a local/full equality or selecting a fresh graph. The fine center bound
is also derived. Coarse transports are fixed before the fine data, while all
reset and partial-coverage estimates belong to one graph of the full map. -/
theorem exists_graph_full_intrinsic_average_of_ball_support
    {α : Type*} (Jfull : Finset α)
    (g : SmoothRiemannianMetric I M) (p : M) {K ι : ℝ}
    (hK : 0 ≤ K) (hι : 0 < ι)
    (hinj : ∀ y ∈ riemannianBallOf g p (3 / 2),
      ENNReal.ofReal ι ≤ framedInjRadius g y)
    (hsec : ∀ y ∈ riemannianBallOf g p 2, ∀ v w : TangentSpace I y,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g y v w| ≤ K ^ 2) :
    let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
    ∀ (Φ : PartialDiffeomorph I.tangent (I.prod I) (TangentBundle I M) (M × M) ∞)
      (L : (x : M) → M → TangentSpace I x),
      Φ.source = {v | v.proj ∈ riemannianBallOf g p (3 / 2) ∧
        Real.sqrt (g.inner v.proj v.snd v.snd) < 4 * ρ} →
      Φ.target = {c | c.1 ∈ riemannianBallOf g p (3 / 2) ∧
        riemannianEDistOf g c.1 c.2 < ENNReal.ofReal (4 * ρ)} →
      (∀ v ∈ Φ.source, Φ v = (v.proj, expMap (I := I) g v.proj v.snd)) →
      (∀ c ∈ Φ.target,
        (⟨c.1, L c.1 c.2⟩ : TangentBundle I M) = Φ.symm c) →
      ∀ b ∈ riemannianBallOf g p (3 / 4), ∀ xi : α → M,
      let Jlocal := Jfull.filter
        (fun i => xi i ∈ riemannianClosedBallOf g b (ρ / 4))
      ∀ Fb : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞,
      ∀ Fi : α → PartialDiffeomorph 𝓘(ℝ, E) I E M ∞,
        Fb.source = ball (0 : E) (2 * ρ) →
        Fb.target = riemannianBallOf g b (2 * ρ) → Fb.toFun = framedExpMap g b →
        (∀ i ∈ Jlocal, (Fi i).source = ball (0 : E) (2 * ρ) ∧
          (Fi i).target = riemannianBallOf g (xi i) (2 * ρ) ∧
          (Fi i).toFun = framedExpMap g (xi i)) →
        let a : α → E := fun i => Fb.symm (xi i)
        let T := fun i => Fb.trans (Fi i).symm
        ∃ A : α → E ≃ₗᵢ[ℝ] E,
          (∀ i, i ∉ Jlocal → A i = LinearIsometryEquiv.refl ℝ E) ∧
          (∀ i ∈ Jlocal,
            (∀ w : E,
              ∃ W : ∀ t : ℝ, TangentSpace I
                  (radialCurve (I := I) g b (normalFrame g b (a i)) t),
                (W 0 : E) = normalFrame g b w ∧
                (∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ
                  (chartRepAt (I := I)
                    (radialCurve (I := I) g b (normalFrame g b (a i))) W t) t) ∧
                (∀ t ∈ Icc (0 : ℝ) 1,
                  covDerivAlong (I := I) g
                    (radialCurve (I := I) g b (normalFrame g b (a i))) W t = 0) ∧
                (W 1 : E) = normalFrame g (xi i) (A i w)) ∧
            ‖a i‖ = (riemannianEDistOf g b (xi i)).toReal ∧
            a i ∈ (T i).source ∧ T i (a i) = 0) ∧
          ∀ s : ℝ, 0 < s → 48 * s ≤ ρ →
          ∀ r t : ℝ, 0 ≤ r → 0 ≤ t → t + 4 * r ≤ s →
          ∀ (planes : α → AffineSubspace ℝ E) [∀ i, Nonempty (planes i)],
          ∀ (φ : α → M → ℝ) (M₀ : ℝ≥0),
          let piL : α → E → E := fun i w => (orthogonalProjection (planes i) w : E)
          let P : α → M → M := fun i x => Fi i (piL i ((Fi i).symm x))
          let V : (x : M) → TangentSpace I x :=
            fun x => ∑ i ∈ Jfull, φ i x • L x (P i x)
          let Q : M → M := fun x => expMap (I := I) g x (V x)
          let Sb : E → E := fun w => Fb.symm (Q (Fb w))
          let ell : α → E → E :=
            fun i w => a i + (A i).symm (piL i (A i (w - a i)))
          let D : α → E →L[ℝ] E := fun i =>
            (A i).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
              ((planes i).direction.starProjection.comp
                (A i).toContinuousLinearEquiv.toContinuousLinearMap)
          ∀ (P₀ : Submodule ℝ E) (a₀ : E) (u : P₀ → P₀ᗮ)
            (U A_cov : Set P₀) (δ₀ δ₁ : ℝ≥0),
          let R : P₀ → E := fun x => a₀ + (x : E) + (u x : E)
          let e₀ : ℝ≥0 := ⟨300000 * K ^ 2 * s ^ 2, by positivity⟩
          let e₁ : ℝ≥0 := ⟨300000 * (1 + (M₀ : ℝ)) * K ^ 2 * s ^ 2, by positivity⟩
          let c : ℝ≥0 := 2 * δ₁ + 2 * M₀ * δ₀ + 2 * e₁
          IsOpen U → Convex ℝ U → A_cov ⊆ U →
          ContDiffOn ℝ 1 u U → (∀ x ∈ U, ‖fderiv ℝ u x‖ ≤ 1) →
          MapsTo R U (ball (0 : E) t) → c < 1 →
          (∀ i ∈ Jfull,
            tsupport (φ i) ⊆ riemannianClosedBallOf g (xi i) (4 * r)) →
          (∀ x ∈ U, ∀ i ∈ Jfull, Fb (R x) ∈ tsupport (φ i) →
            ‖(orthogonalProjection (planes i) (0 : E) : E)‖ ≤ s) →
          (∀ x ∈ U, ∀ i ∈ Jfull, Fb (R x) ∈ tsupport (φ i) →
            ContMDiffAt I 𝓘(ℝ, ℝ) 1 (φ i) (Fb (R x))) →
          (∀ x ∈ U, ∀ i ∈ Jfull, 0 ≤ φ i (Fb (R x))) →
          (∀ x ∈ U, ∑ i ∈ Jfull, φ i (Fb (R x)) ≤ 1) →
          (∀ x ∈ U,
            s * (∑ i ∈ Jfull, ‖fderiv ℝ (fun w => φ i (Fb w)) (R x)‖) ≤ (M₀ : ℝ)) →
          (∀ x ∈ U, ∀ i ∈ Jfull, Fb (R x) ∈ tsupport (φ i) →
            ‖ell i (R x) - (a₀ + (x : E))‖ ≤ (δ₀ : ℝ) * s) →
          (∀ x ∈ U, ∀ i ∈ Jfull, Fb (R x) ∈ tsupport (φ i) →
            ‖D i - P₀.starProjection‖ ≤ δ₁) →
          (∀ x ∈ A_cov, ∀ᶠ q in nhds (Fb (R x)), ∑ i ∈ Jfull, φ i q = 1) →
          let H₀ : P₀ → P₀ := fun x => P₀.orthogonalProjectionOnto (Sb (R x) - a₀)
          ∃ γ : P₀ → P₀ᗮ,
            ContDiffOn ℝ 1 γ (H₀ '' U) ∧
            (Sb ∘ R) '' U = (fun y : P₀ => a₀ + (y : E) + (γ y : E)) '' (H₀ '' U) ∧
            (∀ x ∈ U, γ (H₀ x) = P₀ᗮ.orthogonalProjectionOnto (Sb (R x) - a₀)) ∧
            (∀ x ∈ A_cov, ‖γ (H₀ x)‖ ≤ ((δ₀ + e₀ : ℝ≥0) : ℝ) * s) ∧
            (∀ x ∈ A_cov, ‖fderiv ℝ γ (H₀ x)‖ ≤ (c : ℝ) / (1 - (c : ℝ))) ∧
            InjOn (Sb ∘ R) U ∧ IsOpen (H₀ '' U) ∧
            LipschitzOnWith c (fun x => H₀ x - x) U ∧
            (∀ x ∈ U, ∀ (h ε : ℝ), ‖u x‖ ≤ h * s → ‖fderiv ℝ u x‖ ≤ ε →
              ‖γ (H₀ x)‖ ≤ (h + (δ₀ : ℝ) + (e₀ : ℝ)) * s ∧
              ‖fderiv ℝ γ (H₀ x)‖ ≤
                (ε + 2 * (M₀ : ℝ) * h + (c : ℝ)) / (1 - (c : ℝ))) ∧
            (∀ (v : P₀) (t : ℝ), 0 ≤ t → closedBall v t ⊆ U →
              closedBall v ((1 - (c : ℝ)) * t - ((δ₀ + e₀ : ℝ≥0) : ℝ) * s) ⊆ H₀ '' U) ∧
            (∀ x ∈ U, R x ∈ Fb.source ∧ Q (Fb (R x)) ∈ Fb.target ∧
              ContMDiffAt I I 1 Q (Fb (R x)) ∧ Fb (Sb (R x)) = Q (Fb (R x))) ∧
            MapsTo (fun y : P₀ => a₀ + (y : E) + (γ y : E)) (H₀ '' U) Fb.source ∧
            (fun x => Q (Fb (R x))) '' U =
              (fun y : P₀ => Fb (a₀ + (y : E) + (γ y : E))) '' (H₀ '' U) ∧
            (∀ x ∈ U, Fb (a₀ + (H₀ x : E) + (γ (H₀ x) : E)) = Q (Fb (R x))) ∧
            InjOn (fun x => Q (Fb (R x))) U ∧
            ContMDiffOn I I 1 Q (Fb '' (R '' U)) := by
  classical
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  dsimp only
  intro Φ L hsource htarget hforward htotal b hb xi Fb Fi hbsrc hbtgt hFb hFi
  let Jlocal := Jfull.filter
    (fun i => xi i ∈ riemannianClosedBallOf g b (ρ / 4))
  have hsub : Jlocal ⊆ Jfull := Finset.filter_subset _ _
  have hnear (i : α) (hi : i ∈ Jlocal) :
      xi i ∈ riemannianClosedBallOf g b (ρ / 4) :=
    (Finset.mem_filter.mp hi).2
  obtain ⟨A, hAoutside, hprovenance, hgraph⟩ :=
    exists_graph_intrinsic_average_with_recurrence Jlocal g p hK hι hinj hsec
      Φ L hsource htarget hforward htotal b hb xi hnear Fb Fi hbsrc hbtgt hFb
      hFi
  refine ⟨A, hAoutside, hprovenance, ?_⟩
  intro s hs hsρ r t hr ht hbuffer planes hplanes φ M₀
  let piL : α → E → E := fun i w => (orthogonalProjection (planes i) w : E)
  let P : α → M → M := fun i x => Fi i (piL i ((Fi i).symm x))
  let V : (x : M) → TangentSpace I x :=
    fun x => ∑ i ∈ Jfull, φ i x • L x (P i x)
  let Vlocal : (x : M) → TangentSpace I x :=
    fun x => ∑ i ∈ Jlocal, φ i x • L x (P i x)
  let Q : M → M := fun x => expMap (I := I) g x (V x)
  let Qlocal : M → M := fun x => expMap (I := I) g x (Vlocal x)
  let Sb : E → E := fun w => Fb.symm (Q (Fb w))
  let Slocal : E → E := fun w => Fb.symm (Qlocal (Fb w))
  intro P₀ a₀ u U A_cov δ₀ δ₁
  let R : P₀ → E := fun x => a₀ + (x : E) + (u x : E)
  let e₀ : ℝ≥0 := ⟨300000 * K ^ 2 * s ^ 2, by positivity⟩
  let e₁ : ℝ≥0 := ⟨300000 * (1 + (M₀ : ℝ)) * K ^ 2 * s ^ 2, by positivity⟩
  let c : ℝ≥0 := 2 * δ₁ + 2 * M₀ * δ₀ + 2 * e₁
  intro hU hUc hAU hu hu1 hR hc hsupport hoff hφ hweight hsum hcut hvalue hderiv hcover
  change c < 1 at hc
  let H₀ : P₀ → P₀ := fun x => P₀.orthogonalProjectionOnto (Sb (R x) - a₀)
  let Hlocal : P₀ → P₀ :=
    fun x => P₀.orthogonalProjectionOnto (Slocal (R x) - a₀)
  have hts : t ≤ s := by linarith
  have hcoarse : t + 4 * r ≤ ρ / 4 := by linarith
  have hRlocal : MapsTo R U (ball (0 : E) s) :=
    fun x hx => ball_subset_ball hts (hR hx)
  have hRsource (x : P₀) (hx : x ∈ U) : R x ∈ Fb.source := by
    rw [hbsrc]
    exact ball_subset_ball (by linarith : t ≤ 2 * ρ) (hR hx)
  have hinjb : InjOn (framedExpMap g b) (ball (0 : E) (2 * ρ)) := by
    rw [← hbsrc, ← hFb]
    exact Fb.injOn
  have hradial (w : E) (hw : w ∈ Fb.source) :
      riemannianEDistOf g b (Fb w) ≤ ENNReal.ofReal ‖w‖ := by
    have hd := riemannianEDistOf_expMap_le g b
      (exp_dom_of_inj g b hinjb (hbsrc ▸ hw))
    rw [normalFrame_sqrt] at hd
    change riemannianEDistOf g b (framedExpMap g b w) ≤ _ at hd
    rw [← hFb] at hd
    exact hd
  have hquery (x : P₀) (hx : x ∈ U) :
      Fb (R x) ∈ riemannianClosedBallOf g b t := by
    have hn : ‖R x‖ < t := by
      simpa only [mem_ball, dist_zero_right] using hR hx
    exact (hradial (R x) (hRsource x hx)).trans (ENNReal.ofReal_le_ofReal hn.le)
  have hactiveDistance (i : α) (hi : i ∈ Jfull) (q : M)
      (hq : q ∈ riemannianClosedBallOf g b t) (ha : q ∈ tsupport (φ i)) :
      riemannianEDistOf g b (xi i) ≤ ENNReal.ofReal (t + 4 * r) := by
    have hd : riemannianEDistOf g q (xi i) ≤ ENNReal.ofReal (4 * r) := by
      rw [riemannianEDistOf_comm g q (xi i)]
      exact hsupport i hi ha
    calc
      riemannianEDistOf g b (xi i)
          ≤ riemannianEDistOf g b q + riemannianEDistOf g q (xi i) :=
            riemannianEDistOf_triangle g b q (xi i)
      _ ≤ ENNReal.ofReal t + ENNReal.ofReal (4 * r) := add_le_add hq hd
      _ = ENNReal.ofReal (t + 4 * r) :=
        (ENNReal.ofReal_add ht (by positivity : 0 ≤ 4 * r)).symm
  have homit (i : α) (hi : i ∈ Jfull) (hnot : i ∉ Jlocal)
      (q : M) (hq : q ∈ riemannianClosedBallOf g b t) : q ∉ tsupport (φ i) := by
    intro ha
    apply hnot
    exact Finset.mem_filter.mpr ⟨hi,
      (hactiveDistance i hi q hq ha).trans (ENNReal.ofReal_le_ofReal hcoarse)⟩
  have hclose (x : P₀) (hx : x ∈ U) (i : α) (hi : i ∈ Jlocal)
      (ha : Fb (R x) ∈ tsupport (φ i)) :
      riemannianEDistOf g b (xi i) ≤ ENNReal.ofReal s :=
    (hactiveDistance i (hsub hi) (Fb (R x)) (hquery x hx) ha).trans
      (ENNReal.ofReal_le_ofReal hbuffer)
  have hsumLocal (x : P₀) (hx : x ∈ U) :
      ∑ i ∈ Jlocal, φ i (Fb (R x)) ≤ 1 := by
    apply le_trans ?_ (hsum x hx)
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun i hi _ => hweight x hx i hi)
  have hcutLocal (x : P₀) (hx : x ∈ U) :
      s * (∑ i ∈ Jlocal, ‖fderiv ℝ (fun w => φ i (Fb w)) (R x)‖) ≤ (M₀ : ℝ) := by
    apply le_trans ?_ (hcut x hx)
    apply mul_le_mul_of_nonneg_left ?_ hs.le
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => norm_nonneg _)
  have hcoverLocal (x : P₀) (hx : x ∈ A_cov) :
      ∀ᶠ q in nhds (Fb (R x)), ∑ i ∈ Jlocal, φ i q = 1 := by
    obtain ⟨_, _, _, hθ⟩ :=
      finite_log_average_germs_fixed_subfamily g L Jlocal Jfull hsub φ P
        (riemannianClosedBallOf g b t) homit (Fb (R x)) (hquery x (hAU hx))
    exact hθ.symm.trans (hcover x hx)
  obtain ⟨γ, hγ, himage, hparam, hheight, hslope, hinj, hopen, hlip, hrec, hball,
      hdata, hout, hphysicalImage, hphysicalParam, hphysicalInj, _hphysicalC1⟩ :=
    hgraph s hs hsρ planes φ M₀ P₀ a₀ u U A_cov δ₀ δ₁
      hU hUc hAU hu hu1 hRlocal hc hclose
      (fun x hx i hi => hoff x hx i (hsub hi))
      (fun x hx i hi => hφ x hx i (hsub hi))
      (fun x hx i hi => hweight x hx i (hsub hi)) hsumLocal hcutLocal
      (fun x hx i hi => hvalue x hx i (hsub hi))
      (fun x hx i hi => hderiv x hx i (hsub hi)) hcoverLocal
  have hgerms (x : P₀) (hx : x ∈ U) :
      Q =ᶠ[𝓝 (Fb (R x))] Qlocal ∧ Sb =ᶠ[𝓝 (R x)] Slocal := by
    obtain ⟨hQ, hS, _, _, _⟩ :=
      finite_log_average_chart_germs_fixed_subfamily g L Jlocal Jfull hsub φ P
        (riemannianClosedBallOf g b t) homit Fb.toOpenPartialHomeomorph
        (R x) (hRsource x hx) (hquery x hx)
    exact ⟨hQ, hS⟩
  have hQeq (x : P₀) (hx : x ∈ U) : Q (Fb (R x)) = Qlocal (Fb (R x)) :=
    (hgerms x hx).1.eq_of_nhds
  have hSeq (x : P₀) (hx : x ∈ U) : Sb (R x) = Slocal (R x) :=
    (hgerms x hx).2.eq_of_nhds
  have hHeq (x : P₀) (hx : x ∈ U) : H₀ x = Hlocal x := by
    change P₀.orthogonalProjectionOnto (Sb (R x) - a₀) =
      P₀.orthogonalProjectionOnto (Slocal (R x) - a₀)
    rw [hSeq x hx]
  have hHimage : H₀ '' U = Hlocal '' U := image_congr hHeq
  have hSimage : (Sb ∘ R) '' U = (Slocal ∘ R) '' U :=
    image_congr hSeq
  have hQimage : (fun x => Q (Fb (R x))) '' U =
      (fun x => Qlocal (Fb (R x))) '' U := image_congr hQeq
  have hQC1 (x : P₀) (hx : x ∈ U) : ContMDiffAt I I 1 Q (Fb (R x)) :=
    (hgerms x hx).1.contMDiffAt_iff.mpr (hdata x hx).2.2.1
  refine ⟨γ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hHimage]
    exact hγ
  · rw [hSimage, hHimage]
    exact himage
  · intro x hx
    change γ (H₀ x) = P₀ᗮ.orthogonalProjectionOnto (Sb (R x) - a₀)
    rw [hHeq x hx, hSeq x hx]
    exact hparam x hx
  · intro x hx
    change ‖γ (H₀ x)‖ ≤ ((δ₀ + e₀ : ℝ≥0) : ℝ) * s
    rw [hHeq x (hAU hx)]
    exact hheight x hx
  · intro x hx
    change ‖fderiv ℝ γ (H₀ x)‖ ≤ (c : ℝ) / (1 - (c : ℝ))
    rw [hHeq x (hAU hx)]
    exact hslope x hx
  · intro x hx y hy hxy
    change Sb (R x) = Sb (R y) at hxy
    apply hinj hx hy
    simpa only [Function.comp_apply, hSeq x hx, hSeq y hy] using hxy
  · rw [hHimage]
    exact hopen
  · intro x hx y hy
    change edist (H₀ x - x) (H₀ y - y) ≤ _
    rw [hHeq x hx, hHeq y hy]
    exact hlip hx hy
  · intro x hx h ε hh hdu
    change ‖γ (H₀ x)‖ ≤ (h + (δ₀ : ℝ) + (e₀ : ℝ)) * s ∧
      ‖fderiv ℝ γ (H₀ x)‖ ≤
        (ε + 2 * (M₀ : ℝ) * h + (c : ℝ)) / (1 - (c : ℝ))
    rw [hHeq x hx]
    exact hrec x hx h ε hh hdu
  · intro v τ hτ hτU
    rw [hHimage]
    exact hball v τ hτ hτU
  · intro x hx
    refine ⟨hRsource x hx, ?_, hQC1 x hx, ?_⟩
    · change Q (Fb (R x)) ∈ Fb.target
      rw [hQeq x hx]
      exact (hdata x hx).2.1
    · change Fb (Sb (R x)) = Q (Fb (R x))
      rw [hSeq x hx, hQeq x hx]
      exact (hdata x hx).2.2.2
  · rw [hHimage]
    exact hout
  · rw [hQimage, hHimage]
    exact hphysicalImage
  · intro x hx
    change Fb (a₀ + (H₀ x : E) + (γ (H₀ x) : E)) = Q (Fb (R x))
    rw [hHeq x hx, hQeq x hx]
    exact hphysicalParam x hx
  · intro x hx y hy hxy
    change Q (Fb (R x)) = Q (Fb (R y)) at hxy
    apply hphysicalInj hx hy
    simpa only [hQeq x hx, hQeq y hy] using hxy
  · rintro q ⟨w, ⟨x, hx, rfl⟩, rfl⟩
    exact (hQC1 x hx).contMDiffWithinAt

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end
