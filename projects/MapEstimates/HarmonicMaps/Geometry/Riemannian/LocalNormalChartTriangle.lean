/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Riemannian.LocalMovingCenterGradient
import HarmonicMaps.Geometry.Riemannian.FramedExponentialParallel
import HarmonicMaps.Geometry.Riemannian.NormalExponentialInverse

/-! # Three-leg comparison for parallel transports of a distance-gradient difference -/
noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Exponential Variation CovariantDerivativeAlong VolumeComparison
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- On a short actual radial triangle, parallel transport of the same initial
distance-gradient difference has cubic discrepancy. The third field starts
at the endpoint of the first, so the two routes are genuinely composed. -/
private theorem norm_parallel_radial_triangle_of_squaredDistance_le
    (g : SmoothRiemannianMetric I M) (x b y q : M) {K R r : ℝ} (hR : 0 < R)
    (hwindow : 4 * r < R)
    (hcompactx : IsCompact (riemannianClosedBallOf g x R))
    (hcompactb : IsCompact (riemannianClosedBallOf g b R))
    (hsmall : K ^ 2 * R ^ 2 < (Real.pi / 2) ^ 2)
    (hinjx : InjOn (framedExpMap g x) (Metric.ball (0 : E) R))
    (hinjb : InjOn (framedExpMap g b) (Metric.ball (0 : E) R))
    (hsecx : ∀ z ∈ riemannianBallOf g x R, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2)
    (hsecb : ∀ z ∈ riemannianBallOf g b R, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2)
    (hbxfin : riemannianEDistOf g b x ≠ ⊤)
    (hbx : (riemannianEDistOf g b x).toReal ≤ r)
    (u v : TangentSpace I x) (c : TangentSpace I y)
    (hu : u ∈ expDomain g x) (hv : v ∈ expDomain g x) (hc : c ∈ expDomain g y)
    (huy : expMap g x u = y) (hvq : expMap g x v = q) (hcq : expMap g y c = q)
    (hlenU : Real.sqrt (g.inner x u u) ≤ r)
    (hlenV : Real.sqrt (g.inner x v v) ≤ r)
    (hlenC : Real.sqrt (g.inner y c c) ≤ 2 * r) :
    let W : M → E := fun z =>
      gradFun g (fun a => (1 / 2 : ℝ) * (riemannianEDistOf g x a).toReal ^ 2) z -
      gradFun g (fun a => (1 / 2 : ℝ) * (riemannianEDistOf g b a).toReal ^ 2) z
    let γ₁ := radialCurve (I := I) g x (u : E)
    let γ₂ := radialCurve (I := I) g x (v : E)
    let γ₃ := radialCurve (I := I) g y (c : E)
    ∀ (P₁ : ∀ t : ℝ, TangentSpace I (γ₁ t))
      (P₂ : ∀ t : ℝ, TangentSpace I (γ₂ t))
      (P₃ : ∀ t : ℝ, TangentSpace I (γ₃ t)),
      (∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ (chartRepAt (I := I) γ₁ P₁ t) t) →
      (∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ (chartRepAt (I := I) γ₂ P₂ t) t) →
      (∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ (chartRepAt (I := I) γ₃ P₃ t) t) →
      (∀ t ∈ Icc (0 : ℝ) 1, covDerivAlong (I := I) g γ₁ P₁ t = 0) →
      (∀ t ∈ Icc (0 : ℝ) 1, covDerivAlong (I := I) g γ₂ P₂ t = 0) →
      (∀ t ∈ Icc (0 : ℝ) 1, covDerivAlong (I := I) g γ₃ P₃ t = 0) →
      (P₁ 0 : E) = W x → (P₂ 0 : E) = W x → (P₃ 0 : E) = P₁ 1 →
      (let Z₂ : E := P₂ 1
       let Z₃ : E := P₃ 1
       let Z : TangentSpace I q := show E from Z₂ - Z₃
       Real.sqrt (g.inner q Z Z) ≤ 60 * K ^ 2 * r ^ 3) := by
  let W : M → E := fun z =>
    gradFun g (fun a => (1 / 2 : ℝ) * (riemannianEDistOf g x a).toReal ^ 2) z -
    gradFun g (fun a => (1 / 2 : ℝ) * (riemannianEDistOf g b a).toReal ^ 2) z
  let γ₁ := radialCurve (I := I) g x (u : E)
  let γ₂ := radialCurve (I := I) g x (v : E)
  let γ₃ := radialCurve (I := I) g y (c : E)
  dsimp only
  intro P₁ P₂ P₃ hD₁ hD₂ hD₃ hpar₁ hpar₂ hpar₃ hP₁ hP₂ hP₃
  let p₁ : ℝ → E := fun t => P₁ t
  let p₂ : ℝ → E := fun t => P₂ t
  let p₃ : ℝ → E := fun t => P₃ t
  let G : M → E → E → ℝ := fun z a b => g.inner z a b
  have hxxfin : riemannianEDistOf g x x ≠ ⊤ := by
    rw [riemannianEDistOf_self]
    exact ENNReal.zero_ne_top
  have hxx : (riemannianEDistOf g x x).toReal ≤ (0 : ℝ) := by
    rw [riemannianEDistOf_self, ENNReal.toReal_zero]
  have hfirst := squaredDistance_grad_difference_sub_parallel_le_along_radial_curve
    g x b x hR hcompactx hcompactb hsmall hinjx hinjb hsecx hsecb
    u hu hxxfin hbxfin hxx hbx hlenU (by linarith) (by linarith)
    P₁ hD₁ hpar₁ hP₁
  have hsecond := squaredDistance_grad_difference_sub_parallel_le_along_radial_curve
    g x b x hR hcompactx hcompactb hsmall hinjx hinjb hsecx hsecb
    v hv hxxfin hbxfin hxx hbx hlenV (by linarith) (by linarith)
    P₂ hD₂ hpar₂ hP₂
  have hfirst' : Real.sqrt (G (expMap g x u)
      (W (expMap g x u) - p₁ 1) (W (expMap g x u) - p₁ 1)) ≤
      K ^ 2 * ((0 + r) ^ 2 + (r + r) ^ 2) * r := hfirst
  have hsecond' : Real.sqrt (G (expMap g x v)
      (W (expMap g x v) - p₂ 1) (W (expMap g x v) - p₂ 1)) ≤
      K ^ 2 * ((0 + r) ^ 2 + (r + r) ^ 2) * r := hsecond
  rw [huy] at hfirst'
  rw [hvq] at hsecond'
  have hf : Real.sqrt (G y (W y - p₁ 1) (W y - p₁ 1)) ≤ 5 * K ^ 2 * r ^ 3 :=
    hfirst'.trans_eq (by ring)
  have hs : Real.sqrt (G q (W q - p₂ 1) (W q - p₂ 1)) ≤ 5 * K ^ 2 * r ^ 3 :=
    hsecond'.trans_eq (by ring)
  have hxybound : riemannianEDistOf g x y ≤ ENNReal.ofReal (Real.sqrt (g.inner x u u)) := by
    rw [← huy]
    exact riemannianEDistOf_expMap_le g x hu
  have hxyfin : riemannianEDistOf g x y ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hxybound
  have hxy : (riemannianEDistOf g x y).toReal ≤ r :=
    ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hxybound).trans_eq
      (ENNReal.toReal_ofReal (Real.sqrt_nonneg _))).trans hlenU
  have hbyfin : riemannianEDistOf g b y ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hbxfin, hxyfin⟩)
      (riemannianEDistOf_triangle g b x y)
  have hby : (riemannianEDistOf g b y).toReal ≤ 2 * r := by
    have hh := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hbxfin, hxyfin⟩)
      (riemannianEDistOf_triangle g b x y)
    rw [ENNReal.toReal_add hbxfin hxyfin] at hh
    linarith
  obtain ⟨hT, hseg, hγ, _⟩ := radialCurve_local_data g y c hc
  obtain ⟨Q, hQ₀, hQD, hQpar⟩ := exists_parallel_transport_on_Icc_of_contMDiffOn
    g γ₃ hγ hT zero_le_one hseg (show TangentSpace I (γ₃ 0) from W y)
  let qq : ℝ → E := fun t => Q t
  have hthird := squaredDistance_grad_difference_sub_parallel_le_along_radial_curve
    g x b y hR hcompactx hcompactb hsmall hinjx hinjb hsecx hsecb
    c hc hxyfin hbyfin hxy hby hlenC (by linarith) (by linarith)
    Q hQD hQpar hQ₀
  have hthird' : Real.sqrt (G (expMap g y c)
      (W (expMap g y c) - qq 1) (W (expMap g y c) - qq 1)) ≤
      K ^ 2 * ((r + 2 * r) ^ 2 + (2 * r + 2 * r) ^ 2) * (2 * r) := hthird
  rw [hcq] at hthird'
  have ht : Real.sqrt (G q (W q - qq 1) (W q - qq 1)) ≤ 50 * K ^ 2 * r ^ 3 :=
    hthird'.trans_eq (by ring)
  have hp := norm_parallel_fields_sub_eq_on_Icc g γ₃
    (hγ.of_le (by norm_num)) hT hseg Q P₃ hQD hD₃ hQpar hpar₃
    (right_mem_Icc.mpr zero_le_one)
  change Real.sqrt (G (γ₃ 1) (qq 1 - p₃ 1) (qq 1 - p₃ 1)) =
    Real.sqrt (G (γ₃ 0) (qq 0 - p₃ 0) (qq 0 - p₃ 0)) at hp
  have hγ30 : γ₃ 0 = y := radialCurve_zero g y (c : E)
  have hγ31 : γ₃ 1 = q := (radialCurve_one g y (c : E)).trans hcq
  have hqq0 : qq 0 = W y := hQ₀
  have hp30 : p₃ 0 = p₁ 1 := hP₃
  rw [hγ31, hγ30, hqq0, hp30] at hp
  have hbetween : Real.sqrt (G q (qq 1 - p₃ 1) (qq 1 - p₃ 1)) ≤
      5 * K ^ 2 * r ^ 3 := hp.trans_le hf
  let A : TangentSpace I q := show E from W q - p₂ 1
  let B : TangentSpace I q := show E from W q - qq 1
  let C : TangentSpace I q := show E from qq 1 - p₃ 1
  have hbc := sqrt_inner_add_le g q B C
  have habc := sqrt_inner_add_le g q (-A) (B + C)
  simp only [map_neg, neg_apply, neg_neg] at habc
  have heq : -A + (B + C) = (show TangentSpace I q from p₂ 1 - p₃ 1) := by
    dsimp only [A, B, C]
    abel
  rw [heq] at habc
  exact habc.trans ((add_le_add hs (hbc.trans (add_le_add ht hbetween))).trans_eq (by ring))

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end

/-! # Three-leg comparison for parallel transports of a distance-gradient difference -/
noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Exponential Variation CovariantDerivativeAlong VolumeComparison
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Unit-vector comparison using a genuine auxiliary normal center. -/
private theorem norm_parallel_radial_triangle_unit_le
    (g : SmoothRiemannianMetric I M) (x b y q : M) {K R r : ℝ} (hR : 0 < R) (hr : 0 < r)
    (hwindow : 4 * r < R)
    (hcompactx : IsCompact (riemannianClosedBallOf g x R))
    (hcompactb : IsCompact (riemannianClosedBallOf g b R))
    (hsmall : K ^ 2 * R ^ 2 < (Real.pi / 2) ^ 2)
    (hinjx : InjOn (framedExpMap g x) (Metric.ball (0 : E) R))
    (hinjb : InjOn (framedExpMap g b) (Metric.ball (0 : E) R))
    (hsecx : ∀ z ∈ riemannianBallOf g x R, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2)
    (hsecb : ∀ z ∈ riemannianBallOf g b R, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2)
    (u v : TangentSpace I x) (c : TangentSpace I y)
    (hu : u ∈ expDomain g x) (hv : v ∈ expDomain g x) (hc : c ∈ expDomain g y)
    (huy : expMap g x u = y) (hvq : expMap g x v = q) (hcq : expMap g y c = q)
    (hlenU : Real.sqrt (g.inner x u u) ≤ r)
    (hlenV : Real.sqrt (g.inner x v v) ≤ r)
    (hlenC : Real.sqrt (g.inner y c c) ≤ 2 * r)
    (w : E) (hw : ‖w‖ = 1) (hb : framedExpMap g x (r • w) = b) :
    let γ₁ := radialCurve (I := I) g x (u : E)
    let γ₂ := radialCurve (I := I) g x (v : E)
    let γ₃ := radialCurve (I := I) g y (c : E)
    ∀ (P₁ : ∀ t : ℝ, TangentSpace I (γ₁ t))
      (P₂ : ∀ t : ℝ, TangentSpace I (γ₂ t))
      (P₃ : ∀ t : ℝ, TangentSpace I (γ₃ t)),
      (∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ (chartRepAt (I := I) γ₁ P₁ t) t) →
      (∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ (chartRepAt (I := I) γ₂ P₂ t) t) →
      (∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ (chartRepAt (I := I) γ₃ P₃ t) t) →
      (∀ t ∈ Icc (0 : ℝ) 1, covDerivAlong (I := I) g γ₁ P₁ t = 0) →
      (∀ t ∈ Icc (0 : ℝ) 1, covDerivAlong (I := I) g γ₂ P₂ t = 0) →
      (∀ t ∈ Icc (0 : ℝ) 1, covDerivAlong (I := I) g γ₃ P₃ t = 0) →
      (P₁ 0 : E) = normalFrame g x w →
      (P₂ 0 : E) = normalFrame g x w → (P₃ 0 : E) = P₁ 1 →
      (let Z₂ : E := P₂ 1
       let Z₃ : E := P₃ 1
       let Z : TangentSpace I q := show E from Z₂ - Z₃
       Real.sqrt (g.inner q Z Z) ≤ 60 * K ^ 2 * r ^ 2) := by
  let γ₁ := radialCurve (I := I) g x (u : E)
  let γ₂ := radialCurve (I := I) g x (v : E)
  let γ₃ := radialCurve (I := I) g y (c : E)
  dsimp only
  intro P₁ P₂ P₃ hD₁ hD₂ hD₃ hpar₁ hpar₂ hpar₃ hP₁ hP₂ hP₃
  let a : TangentSpace I x := normalFrame g x (r • w)
  have halen : Real.sqrt (g.inner x a a) = r := by
    rw [normalFrame_sqrt, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hw, mul_one]
  have haR : Real.sqrt (g.inner x a a) < R := by rw [halen]; linarith
  have hadom : a ∈ expDomain g x := exp_dom_of_inj g x hinjx (by
    simpa only [a, Metric.mem_ball, dist_zero_right, normalFrame_sqrt] using haR)
  have hxabound : riemannianEDistOf g x b ≤ ENNReal.ofReal r := by
    have ha := riemannianEDistOf_expMap_le g x hadom
    change riemannianEDistOf g x (framedExpMap g x (r • w)) ≤
      ENNReal.ofReal (Real.sqrt (g.inner x a a)) at ha
    rwa [hb, halen] at ha
  have hbxbound : riemannianEDistOf g b x ≤ ENNReal.ofReal r := by
    rw [riemannianEDistOf_comm]; exact hxabound
  have hbxfin : riemannianEDistOf g b x ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbxbound
  have hbx : (riemannianEDistOf g b x).toReal ≤ r :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbxbound).trans_eq
      (ENNReal.toReal_ofReal hr.le)
  have hx : x ∈ riemannianBallOf g x R := by
    change riemannianEDistOf g x x < ENNReal.ofReal R
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hR
  have hxb : x ∈ riemannianBallOf g b R := hbxbound.trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff hR).mpr (by linarith))
  have hix := (injOn_framedExpMap_iff g x R).mp hinjx
  have hlocx := isLocalDiffeomorphOn_framedExpMap_of_sectional_bound
    g x hinjx hsmall hsecx
  have hlocb := isLocalDiffeomorphOn_framedExpMap_of_sectional_bound
    g b hinjb hsmall hsecb
  let W : M → E := fun z =>
    gradFun g (fun a => (1 / 2 : ℝ) * (riemannianEDistOf g x a).toReal ^ 2) z -
    gradFun g (fun a => (1 / 2 : ℝ) * (riemannianEDistOf g b a).toReal ^ 2) z
  have hWx : W x = a := by
    have hfx := gradient_squaredDistance_eq_neg_of_framedExpMap_eq g x hR
      hinjx hlocx hx hix 0 (by simpa using hR) (expMap_zero g x)
    have hfb := gradient_squaredDistance_eq_neg_of_framedExpMap_eq g b hR
      hinjb hlocb hxb hix a haR hb
    dsimp only [W]
    rw [hfx, hfb]
    simp only [neg_zero, zero_sub, neg_neg]
    rfl
  let S₁ : ∀ t, TangentSpace I (γ₁ t) := fun t => r • P₁ t
  let S₂ : ∀ t, TangentSpace I (γ₂ t) := fun t => r • P₂ t
  let S₃ : ∀ t, TangentSpace I (γ₃ t) := fun t => r • P₃ t
  have hscaleD (γ : ℝ → M) (P : ∀ t, TangentSpace I (γ t))
      (hD : ∀ t ∈ Icc (0 : ℝ) 1,
        DifferentiableAt ℝ (chartRepAt (I := I) γ P t) t) :
      ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ
        (chartRepAt (I := I) γ (fun s => r • P s) t) t := by
    intro t ht
    rw [chartRepAt_smul]
    exact (hD t ht).const_smul r
  have hscalePar (γ : ℝ → M) (P : ∀ t, TangentSpace I (γ t))
      (hp : ∀ t ∈ Icc (0 : ℝ) 1, covDerivAlong (I := I) g γ P t = 0) :
      ∀ t ∈ Icc (0 : ℝ) 1,
        covDerivAlong (I := I) g γ (fun s => r • P s) t = 0 := by
    intro t ht
    rw [covDerivAlong_smul, hp t ht, smul_zero]
  have hS₁ : (S₁ 0 : E) = W x := by
    rw [hWx]
    change r • (P₁ 0 : E) = (normalFrame g x) (r • w)
    rw [hP₁, map_smul]
    rfl
  have hS₂ : (S₂ 0 : E) = W x := by
    rw [hWx]
    change r • (P₂ 0 : E) = (normalFrame g x) (r • w)
    rw [hP₂, map_smul]
    rfl
  have hS₃ : (S₃ 0 : E) = S₁ 1 := by
    change r • (P₃ 0 : E) = r • (P₁ 1 : E)
    rw [hP₃]
    rfl
  have h := norm_parallel_radial_triangle_of_squaredDistance_le
    g x b y q hR hwindow hcompactx hcompactb hsmall hinjx hinjb hsecx hsecb
    hbxfin hbx u v c hu hv hc huy hvq hcq hlenU hlenV hlenC
    S₁ S₂ S₃ (hscaleD γ₁ P₁ hD₁) (hscaleD γ₂ P₂ hD₂) (hscaleD γ₃ P₃ hD₃)
    (hscalePar γ₁ P₁ hpar₁) (hscalePar γ₂ P₂ hpar₂) (hscalePar γ₃ P₃ hpar₃)
    hS₁ hS₂ hS₃
  let a₂ : E := P₂ 1
  let a₃ : E := P₃ 1
  let G : M → E → E → ℝ := fun z a b => g.inner z a b
  change Real.sqrt (G q (r • a₂ - r • a₃) (r • a₂ - r • a₃)) ≤ _ at h
  rw [← smul_sub] at h
  let Z : TangentSpace I q := show E from a₂ - a₃
  change Real.sqrt (g.inner q (r • Z) (r • Z)) ≤ _ at h
  rw [sqrt_inner_smul, abs_of_pos hr] at h
  apply (mul_le_mul_iff_right₀ hr).mp
  change r * Real.sqrt (g.inner q Z Z) ≤ r * (60 * K ^ 2 * r ^ 2)
  exact h.trans_eq (by ring)

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end

/-! # Three-leg comparison for parallel transports of a distance-gradient difference -/
noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Exponential Variation CovariantDerivativeAlong VolumeComparison
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The actual transport realizations turn the unit-vector estimate into an
operator estimate, without a positive-dimensional assumption. -/
private theorem opNorm_parallel_radial_triangle_le
    (g : SmoothRiemannianMetric I M) (x y q : M) {K R r : ℝ} (hR : 0 < R) (hr : 0 < r)
    (hwindow : 4 * r < R)
    (hcompactx : IsCompact (riemannianClosedBallOf g x R))
    (hsmall : K ^ 2 * R ^ 2 < (Real.pi / 2) ^ 2)
    (hinjx : InjOn (framedExpMap g x) (Metric.ball (0 : E) R))
    (hsecx : ∀ z ∈ riemannianBallOf g x R, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2)
    (haux : ∀ w : E, ‖w‖ = 1 →
      let b := framedExpMap g x (r • w)
      IsCompact (riemannianClosedBallOf g b R) ∧
      InjOn (framedExpMap g b) (Metric.ball (0 : E) R) ∧
      ∀ z ∈ riemannianBallOf g b R, ∀ v w : TangentSpace I z,
        LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2)
    (u v : TangentSpace I x) (c : TangentSpace I y)
    (hu : u ∈ expDomain g x) (hv : v ∈ expDomain g x) (hc : c ∈ expDomain g y)
    (huy : expMap g x u = y) (hvq : expMap g x v = q) (hcq : expMap g y c = q)
    (hlenU : Real.sqrt (g.inner x u u) ≤ r)
    (hlenV : Real.sqrt (g.inner x v v) ≤ r)
    (hlenC : Real.sqrt (g.inner y c c) ≤ 2 * r)
    (Axy Axq Ayq : E ≃ₗᵢ[ℝ] E) :
    let γ₁ := radialCurve (I := I) g x (u : E)
    let γ₂ := radialCurve (I := I) g x (v : E)
    let γ₃ := radialCurve (I := I) g y (c : E)
    (∀ w : E, ∃ (P₁ : ∀ t : ℝ, TangentSpace I (γ₁ t))
      (P₂ : ∀ t : ℝ, TangentSpace I (γ₂ t))
      (P₃ : ∀ t : ℝ, TangentSpace I (γ₃ t)),
      (∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ (chartRepAt (I := I) γ₁ P₁ t) t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ (chartRepAt (I := I) γ₂ P₂ t) t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ (chartRepAt (I := I) γ₃ P₃ t) t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, covDerivAlong (I := I) g γ₁ P₁ t = 0) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, covDerivAlong (I := I) g γ₂ P₂ t = 0) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, covDerivAlong (I := I) g γ₃ P₃ t = 0) ∧
      (P₁ 0 : E) = normalFrame g x w ∧
      (P₂ 0 : E) = normalFrame g x w ∧ (P₃ 0 : E) = P₁ 1 ∧
      (P₁ 1 : E) = normalFrame g y (Axy w) ∧
      (P₂ 1 : E) = normalFrame g q (Axq w) ∧
      (P₃ 1 : E) = normalFrame g q (Ayq (Axy w))) →
    ‖Axq.toContinuousLinearEquiv.toContinuousLinearMap -
      Ayq.toContinuousLinearEquiv.toContinuousLinearMap.comp
        Axy.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 60 * K ^ 2 * r ^ 2 := by
  dsimp only
  intro hfields
  let L := Axq.toContinuousLinearEquiv.toContinuousLinearMap -
    Ayq.toContinuousLinearEquiv.toContinuousLinearMap.comp
      Axy.toContinuousLinearEquiv.toContinuousLinearMap
  change ‖L‖ ≤ _
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro w hw
  obtain ⟨P₁, P₂, P₃, hD₁, hD₂, hD₃, hpar₁, hpar₂, hpar₃,
    hP₁, hP₂, hP₃, _, hE₂, hE₃⟩ := hfields w
  obtain ⟨hcompactb, hinjb, hsecb⟩ := haux w hw
  have h := norm_parallel_radial_triangle_unit_le
    g x (framedExpMap g x (r • w)) y q hR hr hwindow
    hcompactx hcompactb hsmall hinjx hinjb hsecx hsecb
    u v c hu hv hc huy hvq hcq hlenU hlenV hlenC w hw rfl
    P₁ P₂ P₃ hD₁ hD₂ hD₃ hpar₁ hpar₂ hpar₃ hP₁ hP₂ hP₃
  let p₂ : E := P₂ 1
  let p₃ : E := P₃ 1
  let G : M → E → E → ℝ := fun z a b => g.inner z a b
  change Real.sqrt (G q (p₂ - p₃) (p₂ - p₃)) ≤ _ at h
  have he₂ : p₂ = (normalFrame g q (Axq w) : E) := hE₂
  have he₃ : p₃ = (normalFrame g q (Ayq (Axy w)) : E) := hE₃
  have he : p₂ - p₃ = (normalFrame g q (Axq w - Ayq (Axy w)) : E) := by
    rw [he₂, he₃]
    exact (map_sub (normalFrame g q) _ _).symm
  rw [he] at h
  change Real.sqrt (g.inner q (normalFrame g q (L w)) (normalFrame g q (L w))) ≤ _ at h
  rwa [normalFrame_sqrt] at h

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end

/-! # Retained normal charts and fixed radial triangle transports -/
noncomputable section
open Bundle Manifold Set DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Exponential Variation VolumeComparison CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Curvature
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]


attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Supplied full normal charts determine one transport between the fixed
centers before query points and radii. The other two radial transports are also
fixed before radii, and their discrepancy is quadratic in the physical scale. -/
theorem exists_retained_normal_chart_parallel_triangle_comparison
    (g : SmoothRiemannianMetric I M) (x y : M) {K R S : ℝ}
    (hS : 0 < S) (hbuffer : 4 * S < R)
    (hsmall : K ^ 2 * R ^ 2 < (Real.pi / 2) ^ 2)
    (hgeom : ∀ b ∈ riemannianClosedBallOf g x S,
      IsCompact (riemannianClosedBallOf g b R) ∧
      InjOn (framedExpMap g b) (Metric.ball (0 : E) R) ∧
      ∀ z ∈ riemannianBallOf g b R, ∀ v w : TangentSpace I z,
        LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2)
    (hy : y ∈ riemannianClosedBallOf g x S)
    (Fx Fy : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    (hxsrc : Fx.source = Metric.ball (0 : E) R)
    (hxtgt : Fx.target = riemannianBallOf g x R)
    (hFx : Fx.toFun = framedExpMap g x)
    (hysrc : Fy.source = Metric.ball (0 : E) R)
    (hytgt : Fy.target = riemannianBallOf g y R)
    (hFy : Fy.toFun = framedExpMap g y) :
    let a := Fx.symm y
    ∃ Axy : E ≃ₗᵢ[ℝ] E,
      (∀ w : E,
        ∃ P : ∀ t : ℝ, TangentSpace I
            (radialCurve (I := I) g x (normalFrame g x a) t),
          (P 0 : E) = normalFrame g x w ∧
          (∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ
            (chartRepAt (I := I) (radialCurve (I := I) g x (normalFrame g x a)) P t) t) ∧
          (∀ t ∈ Icc (0 : ℝ) 1,
            covDerivAlong (I := I) g (radialCurve (I := I) g x (normalFrame g x a)) P t = 0) ∧
          (P 1 : E) = normalFrame g y (Axy w)) ∧
      ∀ q ∈ riemannianClosedBallOf g x S,
        let z := Fx.symm q
        let c := Fy.symm q
        ∃ Axq Ayq : E ≃ₗᵢ[ℝ] E,
          (∀ w : E,
            ∃ P : ∀ t : ℝ, TangentSpace I
                (radialCurve (I := I) g x (normalFrame g x z) t),
              (P 0 : E) = normalFrame g x w ∧
              (∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ
                (chartRepAt (I := I) (radialCurve (I := I) g x (normalFrame g x z)) P t) t) ∧
              (∀ t ∈ Icc (0 : ℝ) 1,
                covDerivAlong (I := I) g (radialCurve (I := I) g x (normalFrame g x z)) P t = 0) ∧
              (P 1 : E) = normalFrame g q (Axq w)) ∧
          (∀ w : E,
            ∃ P : ∀ t : ℝ, TangentSpace I
                (radialCurve (I := I) g y (normalFrame g y c) t),
              (P 0 : E) = normalFrame g y w ∧
              (∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ
                (chartRepAt (I := I) (radialCurve (I := I) g y (normalFrame g y c)) P t) t) ∧
              (∀ t ∈ Icc (0 : ℝ) 1,
                covDerivAlong (I := I) g (radialCurve (I := I) g y (normalFrame g y c)) P t = 0) ∧
              (P 1 : E) = normalFrame g q (Ayq w)) ∧
          ∀ r : ℝ, 0 < r → r ≤ S →
            (riemannianEDistOf g x y).toReal ≤ r →
            (riemannianEDistOf g x q).toReal ≤ r →
            ‖Axq.toContinuousLinearEquiv.toContinuousLinearMap -
              Ayq.toContinuousLinearEquiv.toContinuousLinearMap.comp
                Axy.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 60 * K ^ 2 * r ^ 2 := by
  have hR : 0 < R := by linarith
  have hxself : x ∈ riemannianClosedBallOf g x S := by
    change riemannianEDistOf g x x ≤ ENNReal.ofReal S
    rw [riemannianEDistOf_self]
    exact bot_le
  obtain ⟨hcompactx, hinjx, hsecx⟩ := hgeom x hxself
  obtain ⟨_, hinjy, hsecy⟩ := hgeom y hy
  have hlocx := isLocalDiffeomorphOn_framedExpMap_of_sectional_bound
    g x hinjx hsmall hsecx
  have hlocy := isLocalDiffeomorphOn_framedExpMap_of_sectional_bound
    g y hinjy hsmall hsecy
  have hdata (a : M) (F : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
      (hsrc : F.source = Metric.ball (0 : E) R)
      (htgt : F.target = riemannianBallOf g a R) (hF : F.toFun = framedExpMap g a)
      (hi : InjOn (framedExpMap g a) (Metric.ball (0 : E) R))
      (hl : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞ (framedExpMap g a) (Metric.ball (0 : E) R))
      (q : M) (hq : q ∈ riemannianBallOf g a R) :
      normalFrame g a (F.symm q) ∈ expDomain g a ∧
      ‖F.symm q‖ = (riemannianEDistOf g a q).toReal ∧
      framedExpMap g a (F.symm q) = q := by
    have hqt : q ∈ F.target := htgt.symm ▸ hq
    have hz : F.symm q ∈ Metric.ball (0 : E) R := hsrc ▸ F.map_target hqt
    have he : framedExpMap g a (F.symm q) = q := by
      rw [← hF]; exact F.right_inv hqt
    refine ⟨exp_dom_of_inj g a hi hz, ?_, he⟩
    have hn := norm_eq_riemannianEDist_framedExpMap g a hi hl hz
    rwa [he] at hn
  have hmem (a q : M) {s : ℝ} (hbound : riemannianEDistOf g a q ≤ ENNReal.ofReal s)
      (hsR : s < R) : q ∈ riemannianBallOf g a R :=
    hbound.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hR).mpr hsR)
  have hyR : y ∈ riemannianBallOf g x R := hmem x y hy (by linarith)
  obtain ⟨hadom, hanorm, haend⟩ := hdata x Fx hxsrc hxtgt hFx hinjx hlocx y hyR
  have htransport (a : M) (z : E) (hz : normalFrame g a z ∈ expDomain g a)
      (q : M) (he : framedExpMap g a z = q) :
      ∃ A : E ≃ₗᵢ[ℝ] E, ∀ w : E,
        ∃ P : ∀ t : ℝ, TangentSpace I
            (radialCurve (I := I) g a (normalFrame g a z) t),
          (P 0 : E) = normalFrame g a w ∧
          (∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ
            (chartRepAt (I := I) (radialCurve (I := I) g a (normalFrame g a z)) P t) t) ∧
          (∀ t ∈ Icc (0 : ℝ) 1,
            covDerivAlong (I := I) g (radialCurve (I := I) g a (normalFrame g a z)) P t = 0) ∧
          (P 1 : E) = normalFrame g q (A w) := by
    obtain ⟨A, hA⟩ := exists_parallel_transport_isometry_framed_radialCurve g a z hz
    refine ⟨A, ?_⟩
    intro w
    obtain ⟨P, hP0, hPD, hPpar, hP1⟩ := hA w
    refine ⟨P, hP0, hPD, hPpar, ?_⟩
    let F : M → E → E := fun b v => normalFrame g b v
    let pp : ℝ → E := fun t => P t
    change pp 1 = F (framedExpMap g a z) (A w) at hP1
    rw [he] at hP1
    exact hP1
  obtain ⟨Axy, hAxy⟩ := htransport x (Fx.symm y) hadom y haend
  refine ⟨Axy, hAxy, ?_⟩
  intro q hq
  have hqR : q ∈ riemannianBallOf g x R := hmem x q hq (by linarith)
  obtain ⟨hzdom, hznorm, hzend⟩ := hdata x Fx hxsrc hxtgt hFx hinjx hlocx q hqR
  have hxyfin : riemannianEDistOf g x y ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hy
  have hxqfin : riemannianEDistOf g x q ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hq
  have hyqbound : riemannianEDistOf g y q ≤ ENNReal.ofReal (2 * S) := by
    calc riemannianEDistOf g y q ≤ riemannianEDistOf g y x + riemannianEDistOf g x q :=
          riemannianEDistOf_triangle g y x q
      _ ≤ ENNReal.ofReal S + ENNReal.ofReal S := by
          rw [riemannianEDistOf_comm g y x]
          exact add_le_add hy hq
      _ = ENNReal.ofReal (2 * S) := by rw [← ENNReal.ofReal_add hS.le hS.le]; congr 1; ring
  have hyqR : q ∈ riemannianBallOf g y R := hmem y q hyqbound (by linarith)
  obtain ⟨hcdom, hcnorm, hcend⟩ := hdata y Fy hysrc hytgt hFy hinjy hlocy q hyqR
  obtain ⟨Axq, hAxq⟩ := htransport x (Fx.symm q) hzdom q hzend
  obtain ⟨Ayq, hAyq⟩ := htransport y (Fy.symm q) hcdom q hcend
  refine ⟨Axq, Ayq, hAxq, hAyq, ?_⟩
  intro r hr hrS hxyr hxqr
  have haux (w : E) (hw : ‖w‖ = 1) :
      let b := framedExpMap g x (r • w)
      IsCompact (riemannianClosedBallOf g b R) ∧
      InjOn (framedExpMap g b) (Metric.ball (0 : E) R) ∧
      ∀ z ∈ riemannianBallOf g b R, ∀ v w : TangentSpace I z,
        LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2 := by
    apply hgeom
    have hz : r • w ∈ Metric.ball (0 : E) R := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hw, mul_one]
      linarith
    have he := riemannianEDistOf_expMap_le g x (exp_dom_of_inj g x hinjx hz)
    rw [normalFrame_sqrt, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hw, mul_one] at he
    exact he.trans (ENNReal.ofReal_le_ofReal hrS)
  have hyxfin : riemannianEDistOf g y x ≠ ⊤ := by rwa [riemannianEDistOf_comm]
  have hcLen : Real.sqrt (g.inner y (normalFrame g y (Fy.symm q))
      (normalFrame g y (Fy.symm q))) ≤ 2 * r := by
    rw [normalFrame_sqrt, hcnorm]
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hyxfin, hxqfin⟩)
      (riemannianEDistOf_triangle g y x q)
    rw [ENNReal.toReal_add hyxfin hxqfin, riemannianEDistOf_comm g y x] at h
    linarith
  apply opNorm_parallel_radial_triangle_le g x y q hR hr (by linarith)
    hcompactx hsmall hinjx hsecx haux
    (normalFrame g x (Fx.symm y)) (normalFrame g x (Fx.symm q))
    (normalFrame g y (Fy.symm q)) hadom hzdom hcdom haend hzend hcend
    (by rwa [normalFrame_sqrt, hanorm]) (by rwa [normalFrame_sqrt, hznorm]) hcLen
    Axy Axq Ayq
  intro w
  obtain ⟨P₁, h10, h1D, h1par, h11⟩ := hAxy w
  obtain ⟨P₂, h20, h2D, h2par, h21⟩ := hAxq w
  obtain ⟨P₃, h30, h3D, h3par, h31⟩ := hAyq (Axy w)
  exact ⟨P₁, P₂, P₃, h1D, h2D, h3D, h1par, h2par, h3par,
    h10, h20, h30.trans h11.symm, h11, h21, h31⟩

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end
