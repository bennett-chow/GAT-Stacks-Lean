/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Riemannian.IntrinsicAverageGraphOldSphericalImage
import HarmonicMaps.Geometry.Riemannian.IntrinsicAverageClosedSupport
import HarmonicMaps.Geometry.Riemannian.ExponentialDistance

/-! # Buffered mass of the same full intrinsic update

The coarse center filter precedes all fine data. Physical support
buffers preserve the original full update, and radial uniqueness
lets graph and mass consumers use the same supplied transport.
The estimate concerns arbitrary subsets of the old physical image.

Source: Chow--Jiang--Naber, Chapter6,
c:reifenberg:intrinsic_full_old_mass, working revision V201.
Recursive assigned-plane coherence and the full endpoint remain separate.
-/

noncomputable section

open Bundle Filter Manifold Set DifferentialGeometry Metric EuclideanGeometry MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal BigOperators

namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

open Exponential Variation VolumeComparison CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

open Classical in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- A fixed coarse center filter gives the sharp old-physical-image bound for
the original full update on a buffered graph patch. The actual support radius
derives the active-center bound and the same-map equality. No weights are
renormalized, no graph inverse is chosen, and arbitrary physical subsets remain. -/
theorem exists_full_intrinsic_average_graph_old_spherical_image_bound_of_ball_support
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
          ∀ (φ : α → M → ℝ) (M₀ : ℝ),
          let piL : α → E → E := fun i w => (orthogonalProjection (planes i) w : E)
          let P : α → M → M := fun i x => Fi i (piL i ((Fi i).symm x))
          let V : (x : M) → TangentSpace I x :=
            fun x => ∑ i ∈ Jfull, φ i x • L x (P i x)
          let Q : M → M := fun x => expMap (I := I) g x (V x)
          let ell : α → E → E :=
            fun i w => a i + (A i).symm (piL i (A i (w - a i)))
          ∀ (Horz : Submodule ℝ E) (q₀ : E) (u : Horz → Horzᗮ)
            (U : Set Horz) (γ ε : ℝ),
          let R : Horz → E := fun h => q₀ + (h : E) + (u h : E)
          (∀ h ∈ U, ContDiffAt ℝ 1 u h) → 0 ≤ γ → 0 ≤ ε →
          (∀ h ∈ U, R h ∈ closedBall (0 : E) t) →
          (∀ i ∈ Jfull,
            tsupport (φ i) ⊆ riemannianClosedBallOf g (xi i) (4 * r)) →
          (∀ h ∈ U, ∀ i ∈ Jfull, Fb (R h) ∈ tsupport (φ i) →
            ‖(orthogonalProjection (planes i) (0 : E) : E)‖ ≤ s) →
          (∀ h ∈ U, ∀ i ∈ Jfull, Fb (R h) ∈ tsupport (φ i) →
            ContMDiffAt I 𝓘(ℝ, ℝ) 1 (φ i) (Fb (R h))) →
          (∀ h ∈ U, ∀ i ∈ Jfull, 0 ≤ φ i (Fb (R h))) →
          (∀ h ∈ U, ∑ i ∈ Jfull, φ i (Fb (R h)) ≤ 1) →
          (∀ h ∈ U,
            s * (∑ i ∈ Jfull, ‖fderiv ℝ (fun w => φ i (Fb w)) (R h)‖) ≤ M₀) →
          (∀ h ∈ U, ∀ i ∈ Jfull, Fb (R h) ∈ tsupport (φ i) →
            let F := (A i).symm.toAffineIsometryEquiv.trans
              (AffineIsometryEquiv.constVAdd ℝ E (a i))
            ‖Horz.starProjection -
              ((planes i).map F.toAffineIsometry.toAffineMap).direction.starProjection‖ ≤ γ) →
          (∀ h ∈ U, ∀ i ∈ Jfull, Fb (R h) ∈ tsupport (φ i) →
            ‖ell i q₀ - q₀‖ ≤ γ * s) →
          (∀ h ∈ U, ‖h‖ ≤ s) → (∀ h ∈ U, ‖u h‖ ≤ ε * s) →
          (∀ h ∈ U, ‖fderiv ℝ u h‖ ≤ ε) →
          let c := γ ^ 2 + γ * ε + M₀ * (1 + ε) * (2 * γ ^ 2 + γ * ε)
          let η := ε + γ + γ ^ 2 * ε +
            M₀ * (1 + ε) * (2 * γ + (1 + γ ^ 2) * ε)
          let omega := 2 * c + c ^ 2 + ε ^ 2 + η ^ 2 +
            300000 * (1 + M₀) * K ^ 2 * s ^ 2
          omega ≤ 1 →
          let δ := (2 / 5 : ℝ) * (K ^ 2 * (12 * s) ^ 2)
          let Λ := (1 + δ) * (1 + omega) / (1 - δ)
          ∀ S : Set M, S ⊆ (fun h => Fb (R h)) '' U →
            (⨆ (d : ℝ) (_ : 0 < d),
              ⨅ (N : Set ℕ) (x : N → M) (t : N → ℝ) (_ : ∀ i, 0 < t i)
                (_ : ∀ i, t i ≤ d)
                (_ : Q '' S ⊆ ⋃ i, riemannianBallOf g (x i) (t i)),
                  ∑' i, ENNReal.ofReal (t i) ^ Module.finrank ℝ Horz) ≤
              ENNReal.ofReal Λ ^ Module.finrank ℝ Horz *
                (⨆ (d : ℝ) (_ : 0 < d),
                  ⨅ (N : Set ℕ) (x : N → M) (t : N → ℝ) (_ : ∀ i, 0 < t i)
                    (_ : ∀ i, t i ≤ d)
                    (_ : S ⊆ ⋃ i, riemannianBallOf g (x i) (t i)),
                      ∑' i, ENNReal.ofReal (t i) ^ Module.finrank ℝ Horz) := by
  classical
  dsimp only
  intro Φ L hsource htarget hforward htotal b hb xi Fb Fi hsrc htgt hFb hFi
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  let Jlocal := Jfull.filter
    (fun i => xi i ∈ riemannianClosedBallOf g b (ρ / 4))
  have hsub : Jlocal ⊆ Jfull := Finset.filter_subset _ _
  have hnear (i : α) (hi : i ∈ Jlocal) :
      xi i ∈ riemannianClosedBallOf g b (ρ / 4) :=
    (Finset.mem_filter.mp hi).2
  obtain ⟨A, hAoutside, hprovenance, hmass⟩ :=
    exists_retained_intrinsic_average_graph_old_spherical_image_bound
      Jlocal g p hK hι hinj hsec Φ L hsource htarget hforward htotal
      b hb xi hnear Fb Fi hsrc htgt hFb hFi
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
  intro Horz q₀ u U γ ε
  let R : Horz → E := fun h => q₀ + (h : E) + (u h : E)
  intro hu hγ hε hz hsupport hoff hφ ha hsum hcut hgap hres hh hheight hslope hsmall S hS
  have hts : t ≤ s := by linarith
  have hcoarse : t + 4 * r ≤ ρ / 4 := by linarith
  have hzlocal (x : Horz) (hx : x ∈ U) : R x ∈ closedBall (0 : E) s :=
    closedBall_subset_closedBall hts (hz x hx)
  have hRsource (x : Horz) (hx : x ∈ U) : R x ∈ Fb.source := by
    rw [hsrc]
    exact (closedBall_subset_ball (by linarith : t < 2 * ρ)) (hz x hx)
  have hinjb : InjOn (framedExpMap g b) (ball (0 : E) (2 * ρ)) := by
    rw [← hsrc, ← hFb]
    exact Fb.injOn
  have hquery (x : Horz) (hx : x ∈ U) :
      Fb (R x) ∈ riemannianClosedBallOf g b t := by
    have hd := riemannianEDistOf_expMap_le g b
      (exp_dom_of_inj g b hinjb (hsrc ▸ hRsource x hx))
    rw [normalFrame_sqrt] at hd
    change riemannianEDistOf g b (framedExpMap g b (R x)) ≤ _ at hd
    rw [← hFb] at hd
    have hn : ‖R x‖ ≤ t := by
      simpa only [mem_closedBall, dist_zero_right] using hz x hx
    exact hd.trans (ENNReal.ofReal_le_ofReal hn)
  have hclose (x : Horz) (hx : x ∈ U) (i : α) (hi : i ∈ Jlocal)
      (hactive : Fb (R x) ∈ tsupport (φ i)) :
      riemannianEDistOf g b (xi i) ≤ ENNReal.ofReal s := by
    have hd : riemannianEDistOf g (Fb (R x)) (xi i) ≤ ENNReal.ofReal (4 * r) := by
      rw [riemannianEDistOf_comm g (Fb (R x)) (xi i)]
      exact hsupport i (hsub hi) hactive
    calc
      riemannianEDistOf g b (xi i)
          ≤ riemannianEDistOf g b (Fb (R x)) + riemannianEDistOf g (Fb (R x)) (xi i) :=
            riemannianEDistOf_triangle g b (Fb (R x)) (xi i)
      _ ≤ ENNReal.ofReal t + ENNReal.ofReal (4 * r) := add_le_add (hquery x hx) hd
      _ = ENNReal.ofReal (t + 4 * r) :=
        (ENNReal.ofReal_add ht (by positivity : 0 ≤ 4 * r)).symm
      _ ≤ ENNReal.ofReal s := ENNReal.ofReal_le_ofReal hbuffer
  have hsumLocal (x : Horz) (hx : x ∈ U) :
      ∑ i ∈ Jlocal, φ i (Fb (R x)) ≤ 1 := by
    apply le_trans ?_ (hsum x hx)
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun i hi _ => ha x hx i hi)
  have hcutLocal (x : Horz) (hx : x ∈ U) :
      s * (∑ i ∈ Jlocal, ‖fderiv ℝ (fun w => φ i (Fb w)) (R x)‖) ≤ M₀ := by
    apply le_trans ?_ (hcut x hx)
    apply mul_le_mul_of_nonneg_left ?_ hs.le
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => norm_nonneg _)
  have hQeq (x : Horz) (hx : x ∈ U) : Q (Fb (R x)) = Qlocal (Fb (R x)) := by
    have hgerm := finite_log_average_chart_germs_of_ball_support
      g L Jfull xi b φ P ht (by positivity : 0 ≤ 4 * r) hcoarse
      hsupport Fb.toOpenPartialHomeomorph (R x) (hRsource x hx) (hquery x hx)
    exact hgerm.1.eq_of_nhds
  have himage : Q '' S = Qlocal '' S := by
    apply image_congr
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hS hy
    exact hQeq x hx
  have hlocal := hmass s hs hsρ planes φ M₀ Horz q₀ u U γ ε
    hu hγ hε hzlocal hclose
    (fun x hx i hi => hoff x hx i (hsub hi))
    (fun x hx i hi => hφ x hx i (hsub hi))
    (fun x hx i hi => ha x hx i (hsub hi)) hsumLocal hcutLocal
    (fun x hx i hi => hgap x hx i (hsub hi))
    (fun x hx i hi => hres x hx i (hsub hi)) hh hheight hslope hsmall S hS
  change (⨆ (d : ℝ) (_ : 0 < d),
      ⨅ (N : Set ℕ) (x : N → M) (t : N → ℝ) (_ : ∀ i, 0 < t i)
        (_ : ∀ i, t i ≤ d)
        (_ : Q '' S ⊆ ⋃ i, riemannianBallOf g (x i) (t i)),
          ∑' i, ENNReal.ofReal (t i) ^ Module.finrank ℝ Horz) ≤ _
  rw [himage]
  exact hlocal

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

end

noncomputable section
open Bundle Filter Manifold Set DifferentialGeometry Metric EuclideanGeometry MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal BigOperators
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Exponential Variation VolumeComparison CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Curvature
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

open Classical in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The same supplied transport family gives the buffered sharp mass bound for
the full original update. The coarse filter is fixed before every fine datum.
Only its radial provenance is needed; omitted weights are handled by the
existing full-update buffered mass theorem, without another germ proof. -/
theorem full_intrinsic_average_graph_old_spherical_image_bound_of_parallel_transport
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
        ∀ A : α → E ≃ₗᵢ[ℝ] E,
          (∀ i, i ∉ Jlocal → A i = LinearIsometryEquiv.refl ℝ E) →
          (∀ i ∈ Jlocal, ∀ w : E,
              ∃ W : ∀ t : ℝ, TangentSpace I
                  (radialCurve (I := I) g b (normalFrame g b (a i)) t),
                (W 0 : E) = normalFrame g b w ∧
                (∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ
                  (chartRepAt (I := I)
                    (radialCurve (I := I) g b (normalFrame g b (a i))) W t) t) ∧
                (∀ t ∈ Icc (0 : ℝ) 1,
                  covDerivAlong (I := I) g
                    (radialCurve (I := I) g b (normalFrame g b (a i))) W t = 0) ∧
                (W 1 : E) = normalFrame g (xi i) (A i w)) →
          ∀ s : ℝ, 0 < s → 48 * s ≤ ρ →
          ∀ r t : ℝ, 0 ≤ r → 0 ≤ t → t + 4 * r ≤ s →
          ∀ (planes : α → AffineSubspace ℝ E) [∀ i, Nonempty (planes i)],
          ∀ (φ : α → M → ℝ) (M₀ : ℝ),
          let piL : α → E → E := fun i w => (orthogonalProjection (planes i) w : E)
          let P : α → M → M := fun i x => Fi i (piL i ((Fi i).symm x))
          let V : (x : M) → TangentSpace I x :=
            fun x => ∑ i ∈ Jfull, φ i x • L x (P i x)
          let Q : M → M := fun x => expMap (I := I) g x (V x)
          let ell : α → E → E :=
            fun i w => a i + (A i).symm (piL i (A i (w - a i)))
          ∀ (Horz : Submodule ℝ E) (q₀ : E) (u : Horz → Horzᗮ)
            (U : Set Horz) (γ ε : ℝ),
          let R : Horz → E := fun h => q₀ + (h : E) + (u h : E)
          (∀ h ∈ U, ContDiffAt ℝ 1 u h) → 0 ≤ γ → 0 ≤ ε →
          (∀ h ∈ U, R h ∈ closedBall (0 : E) t) →
          (∀ i ∈ Jfull,
            tsupport (φ i) ⊆ riemannianClosedBallOf g (xi i) (4 * r)) →
          (∀ h ∈ U, ∀ i ∈ Jfull, Fb (R h) ∈ tsupport (φ i) →
            ‖(orthogonalProjection (planes i) (0 : E) : E)‖ ≤ s) →
          (∀ h ∈ U, ∀ i ∈ Jfull, Fb (R h) ∈ tsupport (φ i) →
            ContMDiffAt I 𝓘(ℝ, ℝ) 1 (φ i) (Fb (R h))) →
          (∀ h ∈ U, ∀ i ∈ Jfull, 0 ≤ φ i (Fb (R h))) →
          (∀ h ∈ U, ∑ i ∈ Jfull, φ i (Fb (R h)) ≤ 1) →
          (∀ h ∈ U,
            s * (∑ i ∈ Jfull, ‖fderiv ℝ (fun w => φ i (Fb w)) (R h)‖) ≤ M₀) →
          (∀ h ∈ U, ∀ i ∈ Jfull, Fb (R h) ∈ tsupport (φ i) →
            let F := (A i).symm.toAffineIsometryEquiv.trans
              (AffineIsometryEquiv.constVAdd ℝ E (a i))
            ‖Horz.starProjection -
              ((planes i).map F.toAffineIsometry.toAffineMap).direction.starProjection‖ ≤ γ) →
          (∀ h ∈ U, ∀ i ∈ Jfull, Fb (R h) ∈ tsupport (φ i) →
            ‖ell i q₀ - q₀‖ ≤ γ * s) →
          (∀ h ∈ U, ‖h‖ ≤ s) → (∀ h ∈ U, ‖u h‖ ≤ ε * s) →
          (∀ h ∈ U, ‖fderiv ℝ u h‖ ≤ ε) →
          let c := γ ^ 2 + γ * ε + M₀ * (1 + ε) * (2 * γ ^ 2 + γ * ε)
          let η := ε + γ + γ ^ 2 * ε +
            M₀ * (1 + ε) * (2 * γ + (1 + γ ^ 2) * ε)
          let omega := 2 * c + c ^ 2 + ε ^ 2 + η ^ 2 +
            300000 * (1 + M₀) * K ^ 2 * s ^ 2
          omega ≤ 1 →
          let δ := (2 / 5 : ℝ) * (K ^ 2 * (12 * s) ^ 2)
          let Λ := (1 + δ) * (1 + omega) / (1 - δ)
          ∀ S : Set M, S ⊆ (fun h => Fb (R h)) '' U →
            (⨆ (d : ℝ) (_ : 0 < d),
              ⨅ (N : Set ℕ) (x : N → M) (t : N → ℝ) (_ : ∀ i, 0 < t i)
                (_ : ∀ i, t i ≤ d)
                (_ : Q '' S ⊆ ⋃ i, riemannianBallOf g (x i) (t i)),
                  ∑' i, ENNReal.ofReal (t i) ^ Module.finrank ℝ Horz) ≤
              ENNReal.ofReal Λ ^ Module.finrank ℝ Horz *
                (⨆ (d : ℝ) (_ : 0 < d),
                  ⨅ (N : Set ℕ) (x : N → M) (t : N → ℝ) (_ : ∀ i, 0 < t i)
                    (_ : ∀ i, t i ≤ d)
                    (_ : S ⊆ ⋃ i, riemannianBallOf g (x i) (t i)),
                      ∑' i, ENNReal.ofReal (t i) ^ Module.finrank ℝ Horz) := by
  classical
  dsimp only
  intro Φ L hsource htarget hforward htotal b hb xi Fb Fi hsrc htgt hFb hFi
    A hAoutside hA
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  let Jlocal := Jfull.filter
    (fun i => xi i ∈ riemannianClosedBallOf g b (ρ / 4))
  have hmax : 0 < max (1 : ℝ) K := lt_max_of_lt_left zero_lt_one
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  obtain ⟨B, hBoutside, hBprovenance, hmass⟩ :=
    exists_full_intrinsic_average_graph_old_spherical_image_bound_of_ball_support
      Jfull g p hK hι hinj hsec Φ L hsource htarget hforward htotal
      b hb xi Fb Fi hsrc htgt hFb hFi
  have hAB : A = B := by
    funext i
    by_cases hi : i ∈ Jlocal
    · have hnear : xi i ∈ riemannianClosedBallOf g b (ρ / 4) :=
        (Finset.mem_filter.mp hi).2
      have hxi : xi i ∈ Fb.target := by
        rw [htgt]
        exact hnear.trans_lt
          ((ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 2 * ρ)).mpr (by linarith))
      exact normal_chart_parallel_transport_isometry_eq g b (xi i)
        Fb hsrc hFb hxi (A i) (B i) (hA i hi) (hBprovenance i hi).1
    · exact (hAoutside i hi).trans (hBoutside i hi).symm
  subst B
  exact hmass

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end
