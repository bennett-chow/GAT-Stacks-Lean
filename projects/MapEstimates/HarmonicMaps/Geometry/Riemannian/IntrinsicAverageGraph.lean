/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Riemannian.IntrinsicAverageRetainedAffine
import HarmonicMaps.Geometry.Riemannian.IntrinsicAverageNormalPatch
import HarmonicMaps.Geometry.Riemannian.IntrinsicAverageRegularity
import HarmonicMaps.Analysis.InnerProductSpace.WeightedGraphImage
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! # The actual intrinsic graph with coverage reset and partial recurrence

The coarse transport family precedes every fine scale and graph. The same
full intrinsic Q has its actual domains, physical image, regularity and
injectivity. One graph witness retains the old outputs and the pointwise
height/slope recurrence for every supplied local height and slope bound.
Recursive assigned-plane coherence and integrated mass remain separate.

Source: Chow--Jiang--Naber, Chapter6, p:reifenberg:intrinsic_actual_graph
and c:reifenberg:intrinsic_graph_partial_coverage, working revision V195.
-/

noncomputable section

open Bundle Manifold Set DifferentialGeometry Metric EuclideanGeometry
open scoped Manifold ContDiff Topology ENNReal BigOperators NNReal

namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

open Exponential Variation VolumeComparison CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

local instance intrinsicGraphNormedSpace (P : Submodule ℝ E) : NormedSpace ℝ P :=
  P.normedSpace
local instance intrinsicGraphOrthogonalNormedSpace (P : Submodule ℝ E) :
    NormedSpace ℝ Pᗮ := Pᗮ.normedSpace

/-- One graph for the same full intrinsic update retains both coverage reset
and partial-coverage recurrence. Its height and slope parameters are quantified
after the graph witness. The coarse transports precede every fine scale, and
all fine geometry, coherence and cutoff bounds are imposed only along the
supplied old graph. The actual Q, chart domains, physical image, regularity and
injectivity are retained; the recurrence is derived from the same weighted
comparison and the same orthogonal graph construction. -/
theorem exists_graph_intrinsic_average_with_recurrence
    {α : Type*} (J : Finset α)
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
      (∀ i ∈ J, xi i ∈ riemannianClosedBallOf g b (ρ / 4)) →
      ∀ Fb : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞,
      ∀ Fi : α → PartialDiffeomorph 𝓘(ℝ, E) I E M ∞,
        Fb.source = ball (0 : E) (2 * ρ) →
        Fb.target = riemannianBallOf g b (2 * ρ) → Fb.toFun = framedExpMap g b →
        (∀ i ∈ J, (Fi i).source = ball (0 : E) (2 * ρ) ∧
          (Fi i).target = riemannianBallOf g (xi i) (2 * ρ) ∧
          (Fi i).toFun = framedExpMap g (xi i)) →
        let a : α → E := fun i => Fb.symm (xi i)
        let T := fun i => Fb.trans (Fi i).symm
        ∃ A : α → E ≃ₗᵢ[ℝ] E,
          (∀ i, i ∉ J → A i = LinearIsometryEquiv.refl ℝ E) ∧
          (∀ i ∈ J,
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
          ∀ (planes : α → AffineSubspace ℝ E) [∀ i, Nonempty (planes i)],
          ∀ (φ : α → M → ℝ) (M₀ : ℝ≥0),
          let piL : α → E → E := fun i w => (orthogonalProjection (planes i) w : E)
          let P : α → M → M := fun i x => Fi i (piL i ((Fi i).symm x))
          let V : (x : M) → TangentSpace I x :=
            fun x => ∑ i ∈ J, φ i x • L x (P i x)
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
          MapsTo R U (ball (0 : E) s) → c < 1 →
          (∀ x ∈ U, ∀ i ∈ J, Fb (R x) ∈ tsupport (φ i) →
            riemannianEDistOf g b (xi i) ≤ ENNReal.ofReal s) →
          (∀ x ∈ U, ∀ i ∈ J, Fb (R x) ∈ tsupport (φ i) →
            ‖(orthogonalProjection (planes i) (0 : E) : E)‖ ≤ s) →
          (∀ x ∈ U, ∀ i ∈ J, Fb (R x) ∈ tsupport (φ i) →
            ContMDiffAt I 𝓘(ℝ, ℝ) 1 (φ i) (Fb (R x))) →
          (∀ x ∈ U, ∀ i ∈ J, 0 ≤ φ i (Fb (R x))) →
          (∀ x ∈ U, ∑ i ∈ J, φ i (Fb (R x)) ≤ 1) →
          (∀ x ∈ U,
            s * (∑ i ∈ J, ‖fderiv ℝ (fun w => φ i (Fb w)) (R x)‖) ≤ (M₀ : ℝ)) →
          (∀ x ∈ U, ∀ i ∈ J, Fb (R x) ∈ tsupport (φ i) →
            ‖ell i (R x) - (a₀ + (x : E))‖ ≤ (δ₀ : ℝ) * s) →
          (∀ x ∈ U, ∀ i ∈ J, Fb (R x) ∈ tsupport (φ i) →
            ‖D i - P₀.starProjection‖ ≤ δ₁) →
          (∀ x ∈ A_cov, ∀ᶠ q in nhds (Fb (R x)), ∑ i ∈ J, φ i q = 1) →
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
  dsimp only
  intro Φ L hsource htarget hforward htotal b hb xi hnear Fb Fi hbsrc hbtgt hFb hFi
  let a : α → E := fun i => Fb.symm (xi i)
  obtain ⟨A, hAoutside, hprovenance, hcomparison⟩ :=
    exists_retained_intrinsic_average_affine_comparison J g p hK hι hinj hsec
      Φ L hsource htarget hforward htotal b hb xi hnear Fb Fi hbsrc hbtgt hFb hFi
  refine ⟨A, hAoutside, hprovenance, ?_⟩
  intro s hs hsρ planes hplanes φ M₀
  let piL : α → E → E := fun i w => (orthogonalProjection (planes i) w : E)
  let P : α → M → M := fun i x => Fi i (piL i ((Fi i).symm x))
  let V : (x : M) → TangentSpace I x := fun x => ∑ i ∈ J, φ i x • L x (P i x)
  let Q : M → M := fun x => expMap (I := I) g x (V x)
  let Sb : E → E := fun w => Fb.symm (Q (Fb w))
  let ell : α → E → E := fun i w => a i + (A i).symm (piL i (A i (w - a i)))
  let ψ : α → E → ℝ := fun i w => φ i (Fb w)
  let σ₀ : E → E := fun w => w + ∑ i ∈ J, ψ i w • (ell i w - w)
  let D : α → E →L[ℝ] E := fun i =>
    (A i).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((planes i).direction.starProjection.comp
        (A i).toContinuousLinearEquiv.toContinuousLinearMap)
  intro P₀ a₀ u U A_cov δ₀ δ₁
  let R : P₀ → E := fun x => a₀ + (x : E) + (u x : E)
  let e₀ : ℝ≥0 := ⟨300000 * K ^ 2 * s ^ 2, by positivity⟩
  let e₁ : ℝ≥0 := ⟨300000 * (1 + (M₀ : ℝ)) * K ^ 2 * s ^ 2, by positivity⟩
  let c : ℝ≥0 := 2 * δ₁ + 2 * M₀ * δ₀ + 2 * e₁
  intro hU hUc hAU hu hu1 hR hc hclose hoff hφ hweight hsum hcut hvalue hderiv hcover
  change c < 1 at hc
  let H₀ : P₀ → P₀ := fun x => P₀.orthogonalProjectionOnto (Sb (R x) - a₀)
  have hdata (x : P₀) (hx : x ∈ U) :
      R x ∈ Fb.source ∧ Q (Fb (R x)) ∈ Fb.target ∧
      ContMDiffAt I I 1 Q (Fb (R x)) ∧ ContDiffAt ℝ 1 Sb (R x) ∧
      ‖Sb (R x) - σ₀ (R x)‖ ≤ (e₀ : ℝ) * s ∧
      ‖fderiv ℝ Sb (R x) - fderiv ℝ σ₀ (R x)‖ ≤ e₁ := by
    obtain ⟨_, hz, _, hQ, _, _, hQC1, hSb, _, _, hv, hd⟩ :=
      hcomparison s hs hsρ planes φ (M₀ : ℝ) (R x)
        (ball_subset_closedBall (hR hx)) (hclose x hx) (hoff x hx) (hφ x hx)
        (hweight x hx) (hsum x hx) (hcut x hx)
    refine ⟨hz, hQ, hQC1, hSb, ?_, hd⟩
    change ‖Sb (R x) - σ₀ (R x)‖ ≤ (300000 * K ^ 2 * s ^ 2) * s
    convert hv using 1
    ring
  have hchart (x : P₀) (hx : x ∈ U) :
      ContMDiffAt 𝓘(ℝ, E) I 1 Fb (R x) :=
    (Fb.contMDiffOn.contMDiffAt (Fb.open_source.mem_nhds (hdata x hx).1)).of_le
      (by norm_num)
  have hactive (x : P₀) (hx : x ∈ U) (i : α)
      (hxi : R x ∈ tsupport (ψ i)) : Fb (R x) ∈ tsupport (φ i) := by
    by_contra hn
    have hzero := (hchart x hx).continuousAt.eventually
      (notMem_tsupport_iff_eventuallyEq.mp hn)
    change ∀ᶠ w in nhds (R x), ψ i w = 0 at hzero
    exact (notMem_tsupport_iff_eventuallyEq.mpr hzero) hxi
  have hψ (x : P₀) (hx : x ∈ U) (i : α) (hi : i ∈ J) :
      ContDiffAt ℝ 1 (ψ i) (R x) := by
    have hphysical : ContMDiffAt I 𝓘(ℝ, ℝ) 1 (φ i) (Fb (R x)) := by
      by_cases ha : Fb (R x) ∈ tsupport (φ i)
      · exact hφ x hx i hi ha
      · exact (contMDiffAt_const : ContMDiffAt I 𝓘(ℝ, ℝ) 1
          (fun _ : M => (0 : ℝ)) (Fb (R x))).congr_of_eventuallyEq
            (notMem_tsupport_iff_eventuallyEq.mp ha)
    exact (hphysical.comp (R x) (hchart x hx)).contDiffAt
  have hell_eq (i : α) : ell i = fun w => D i w +
      (a i + (A i).symm (orthogonalProjection (planes i) (0 : E) : E) - D i (a i)) := by
    funext w
    change a i + (A i).symm (piL i (A i (w - a i))) = _
    rw [show piL i (A i (w - a i)) =
      (planes i).direction.starProjection (A i (w - a i)) +
        (orthogonalProjection (planes i) (0 : E) : E) from
          (planes i).orthogonalProjection_eq_starProjection_add _]
    change a i + (A i).symm ((planes i).direction.starProjection (A i (w - a i)) +
      (orthogonalProjection (planes i) (0 : E) : E)) =
        (A i).symm ((planes i).direction.starProjection (A i w)) +
          (a i + (A i).symm (orthogonalProjection (planes i) (0 : E) : E) -
            (A i).symm ((planes i).direction.starProjection (A i (a i))))
    simp only [map_add, map_sub]
    abel
  have hellc (i : α) : ContDiff ℝ 1 (ell i) := by
    rw [hell_eq]
    exact (D i).contDiff.add contDiff_const
  have hellD (i : α) (w : E) : fderiv ℝ (ell i) w = D i := by
    rw [hell_eq, fderiv_add_const, (D i).fderiv]
  have hψweight (x : P₀) (hx : x ∈ U) (i : α) (hi : i ∈ J) :
      0 ≤ ψ i (R x) := hweight x hx i hi
  have hψsum (x : P₀) (hx : x ∈ U) : ∑ i ∈ J, ψ i (R x) ≤ 1 :=
    hsum x hx
  have hψcut (x : P₀) (hx : x ∈ U) :
      ∑ i ∈ J, ‖fderiv ℝ (ψ i) (R x)‖ ≤ (M₀ : ℝ) / s :=
    (le_div_iff₀ hs).mpr (by
      simpa only [mul_comm] using hcut x hx)
  have hψcover (x : P₀) (hx : x ∈ A_cov) :
      ∀ᶠ w in nhds (R x), ∑ i ∈ J, ψ i w = 1 :=
    (hchart x (hAU hx)).continuousAt.eventually (hcover x hx)
  obtain ⟨γ, hγ, himage, hparam, hheight, hslope, hinj, hopen, hlip, hrec, hball, _⟩ :=
    P₀.exists_contDiffOn_graph_perturbed_weighted_image_with_recurrence
      a₀ J ψ ell Sb (δ₀ := δ₀) (δ₁ := δ₁) (M := M₀) (e₀ := e₀) (e₁ := e₁)
      hs hU hUc hAU hu hu1 hc hψ (fun _ _ i _ _ => (hellc i).contDiffAt)
      hψweight hψsum hψcut
      (fun x hx i hi ha => hvalue x hx i hi (hactive x hx i ha))
      (fun x hx i hi ha => by
        rw [hellD]
        exact hderiv x hx i hi (hactive x hx i ha))
      hψcover (fun x hx => (hdata x hx).2.2.2.1)
      (fun x hx => (hdata x hx).2.2.2.2.1)
      (fun x hx => (hdata x hx).2.2.2.2.2)
  have hgraph (x : P₀) (hx : x ∈ U) :
      a₀ + (H₀ x : E) + (γ (H₀ x) : E) = Sb (R x) := by
    rw [hparam x hx]
    change a₀ + P₀.starProjection (Sb (R x) - a₀) +
      P₀ᗮ.starProjection (Sb (R x) - a₀) = _
    rw [add_assoc, P₀.starProjection_add_starProjection_orthogonal]
    abel
  have hreal (x : P₀) (hx : x ∈ U) : Fb (Sb (R x)) = Q (Fb (R x)) :=
    Fb.right_inv (hdata x hx).2.1
  have hout : MapsTo (fun y : P₀ => a₀ + (y : E) + (γ y : E)) (H₀ '' U) Fb.source := by
    rintro y ⟨x, hx, rfl⟩
    change a₀ + (H₀ x : E) + (γ (H₀ x) : E) ∈ Fb.source
    rw [hgraph x hx]
    exact Fb.map_target (hdata x hx).2.1
  have hphysicalImage : (fun x => Q (Fb (R x))) '' U =
      (fun y : P₀ => Fb (a₀ + (y : E) + (γ y : E))) '' (H₀ '' U) := by
    ext q
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨H₀ x, ⟨x, hx, rfl⟩, ?_⟩
      change Fb (a₀ + (H₀ x : E) + (γ (H₀ x) : E)) = Q (Fb (R x))
      rw [hgraph x hx, hreal x hx]
    · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨x, hx, ?_⟩
      change Q (Fb (R x)) = Fb (a₀ + (H₀ x : E) + (γ (H₀ x) : E))
      rw [hgraph x hx, hreal x hx]
  have hphysicalInj : InjOn (fun x => Q (Fb (R x))) U := by
    intro x hx y hy hxy
    apply hinj hx hy
    exact congrArg Fb.symm hxy
  have hphysicalC1 : ContMDiffOn I I 1 Q (Fb '' (R '' U)) := by
    rintro q ⟨w, ⟨x, hx, rfl⟩, rfl⟩
    exact (hdata x hx).2.2.1.contMDiffWithinAt
  refine ⟨γ, hγ, himage, hparam, hheight, hslope, hinj, hopen, hlip, hrec, hball,
    ?_, hout, hphysicalImage, ?_, hphysicalInj, hphysicalC1⟩
  · intro x hx
    exact ⟨(hdata x hx).1, (hdata x hx).2.1, (hdata x hx).2.2.1, hreal x hx⟩
  · intro x hx
    rw [hgraph x hx, hreal x hx]

/-- The same intrinsic exponential average maps a supplied graph to one exact
physical graph. Only the retained affine projection coherence and a genuine
neighborhood partition identity are supplied; curvature error, chart domains,
regularity of the actual Q and the graph image are derived. Coarse geometry
holds for the fixed finite family. Fine geometry and cutoff bounds are
required only at closed-active actual graph points. The same transport family
and the same full Q survive every fine scale. -/
theorem exists_graph_intrinsic_average_of_retained_affine_bounds
    {α : Type*} (J : Finset α)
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
      (∀ i ∈ J, xi i ∈ riemannianClosedBallOf g b (ρ / 4)) →
      ∀ Fb : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞,
      ∀ Fi : α → PartialDiffeomorph 𝓘(ℝ, E) I E M ∞,
        Fb.source = ball (0 : E) (2 * ρ) →
        Fb.target = riemannianBallOf g b (2 * ρ) → Fb.toFun = framedExpMap g b →
        (∀ i ∈ J, (Fi i).source = ball (0 : E) (2 * ρ) ∧
          (Fi i).target = riemannianBallOf g (xi i) (2 * ρ) ∧
          (Fi i).toFun = framedExpMap g (xi i)) →
        let a : α → E := fun i => Fb.symm (xi i)
        let T := fun i => Fb.trans (Fi i).symm
        ∃ A : α → E ≃ₗᵢ[ℝ] E,
          (∀ i, i ∉ J → A i = LinearIsometryEquiv.refl ℝ E) ∧
          (∀ i ∈ J,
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
          ∀ (planes : α → AffineSubspace ℝ E) [∀ i, Nonempty (planes i)],
          ∀ (φ : α → M → ℝ) (M₀ : ℝ≥0),
          let piL : α → E → E := fun i w => (orthogonalProjection (planes i) w : E)
          let P : α → M → M := fun i x => Fi i (piL i ((Fi i).symm x))
          let V : (x : M) → TangentSpace I x :=
            fun x => ∑ i ∈ J, φ i x • L x (P i x)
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
          MapsTo R U (ball (0 : E) s) → c < 1 →
          (∀ x ∈ U, ∀ i ∈ J, Fb (R x) ∈ tsupport (φ i) →
            riemannianEDistOf g b (xi i) ≤ ENNReal.ofReal s) →
          (∀ x ∈ U, ∀ i ∈ J, Fb (R x) ∈ tsupport (φ i) →
            ‖(orthogonalProjection (planes i) (0 : E) : E)‖ ≤ s) →
          (∀ x ∈ U, ∀ i ∈ J, Fb (R x) ∈ tsupport (φ i) →
            ContMDiffAt I 𝓘(ℝ, ℝ) 1 (φ i) (Fb (R x))) →
          (∀ x ∈ U, ∀ i ∈ J, 0 ≤ φ i (Fb (R x))) →
          (∀ x ∈ U, ∑ i ∈ J, φ i (Fb (R x)) ≤ 1) →
          (∀ x ∈ U,
            s * (∑ i ∈ J, ‖fderiv ℝ (fun w => φ i (Fb w)) (R x)‖) ≤ (M₀ : ℝ)) →
          (∀ x ∈ U, ∀ i ∈ J, Fb (R x) ∈ tsupport (φ i) →
            ‖ell i (R x) - (a₀ + (x : E))‖ ≤ (δ₀ : ℝ) * s) →
          (∀ x ∈ U, ∀ i ∈ J, Fb (R x) ∈ tsupport (φ i) →
            ‖D i - P₀.starProjection‖ ≤ δ₁) →
          (∀ x ∈ A_cov, ∀ᶠ q in nhds (Fb (R x)), ∑ i ∈ J, φ i q = 1) →
          let H₀ : P₀ → P₀ := fun x => P₀.orthogonalProjectionOnto (Sb (R x) - a₀)
          ∃ γ : P₀ → P₀ᗮ,
            ContDiffOn ℝ 1 γ (H₀ '' U) ∧
            (Sb ∘ R) '' U = (fun y : P₀ => a₀ + (y : E) + (γ y : E)) '' (H₀ '' U) ∧
            (∀ x ∈ U, γ (H₀ x) = P₀ᗮ.orthogonalProjectionOnto (Sb (R x) - a₀)) ∧
            (∀ x ∈ A_cov, ‖γ (H₀ x)‖ ≤ ((δ₀ + e₀ : ℝ≥0) : ℝ) * s) ∧
            (∀ x ∈ A_cov, ‖fderiv ℝ γ (H₀ x)‖ ≤ (c : ℝ) / (1 - (c : ℝ))) ∧
            InjOn (Sb ∘ R) U ∧ IsOpen (H₀ '' U) ∧
            LipschitzOnWith c (fun x => H₀ x - x) U ∧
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
  dsimp only
  intro Φ L hsource htarget hforward htotal b hb xi hnear Fb Fi hbsrc hbtgt hFb hFi
  obtain ⟨A, hAoutside, hprovenance, hgraph⟩ :=
    exists_graph_intrinsic_average_with_recurrence J g p hK hι hinj hsec
      Φ L hsource htarget hforward htotal b hb xi hnear Fb Fi hbsrc hbtgt hFb hFi
  refine ⟨A, hAoutside, hprovenance, ?_⟩
  intro s hs hsρ planes hplanes φ M₀ P₀ a₀ u U A_cov δ₀ δ₁ hU hUc hAU hu hu1 hR hc
    hclose hoff hφ hweight hsum hcut hvalue hderiv hcover
  obtain ⟨γ, hγ, himage, hparam, hheight, hslope, hinj, hopen, hlip, _hrec, hball,
      hdata, hout, hphysicalImage, hphysicalParam, hphysicalInj, hphysicalC1⟩ :=
    hgraph s hs hsρ planes φ M₀ P₀ a₀ u U A_cov δ₀ δ₁
      hU hUc hAU hu hu1 hR hc hclose hoff hφ hweight hsum hcut hvalue hderiv hcover
  exact ⟨γ, hγ, himage, hparam, hheight, hslope, hinj, hopen, hlip, hball,
    hdata, hout, hphysicalImage, hphysicalParam, hphysicalInj, hphysicalC1⟩

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end
