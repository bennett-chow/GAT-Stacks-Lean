/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Riemannian.FramedExponentialParallel
import HarmonicMaps.Geometry.Riemannian.IntrinsicAverageGraphPhysicalTangent
import HarmonicMaps.Geometry.Riemannian.EmbeddedSphericalImage
import HarmonicMaps.Geometry.NormalGraphEmbedding
import HarmonicMaps.Geometry.Riemannian.IntrinsicAverageGraphTangentVolume
import HarmonicMaps.Geometry.Riemannian.SphericalMeasure

/-! # Sharp mass relative to the actual retained old physical image

Source: Chow--Jiang--Naber, working revision V200, Chapter2,
p:spherical:embedded_c1_image, and Chapter6,
c:reifenberg:intrinsic_old_spherical_image.
The exact maps, original metric and arbitrary queried subsets are retained.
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

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The same retained intrinsic update has the sharp spherical image bound
relative to the actual old physical graph. No positive rank, nonempty carrier,
finite mass, or measurable-subset assumption is required. The tangent factor
contains exactly the input/output metric factors and the derived tangent error. -/
theorem exists_retained_intrinsic_average_graph_old_spherical_image_bound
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
          ∀ (φ : α → M → ℝ) (M₀ : ℝ),
          let piL : α → E → E := fun i w => (orthogonalProjection (planes i) w : E)
          let P : α → M → M := fun i x => Fi i (piL i ((Fi i).symm x))
          let V : (x : M) → TangentSpace I x :=
            fun x => ∑ i ∈ J, φ i x • L x (P i x)
          let Q : M → M := fun x => expMap (I := I) g x (V x)
          let ell : α → E → E :=
            fun i w => a i + (A i).symm (piL i (A i (w - a i)))
          ∀ (Horz : Submodule ℝ E) (q₀ : E) (u : Horz → Horzᗮ)
            (U : Set Horz) (γ ε : ℝ),
          let R : Horz → E := fun h => q₀ + (h : E) + (u h : E)
          (∀ h ∈ U, ContDiffAt ℝ 1 u h) → 0 ≤ γ → 0 ≤ ε →
          (∀ h ∈ U, R h ∈ closedBall (0 : E) s) →
          (∀ h ∈ U, ∀ i ∈ J, Fb (R h) ∈ tsupport (φ i) →
            riemannianEDistOf g b (xi i) ≤ ENNReal.ofReal s) →
          (∀ h ∈ U, ∀ i ∈ J, Fb (R h) ∈ tsupport (φ i) →
            ‖(orthogonalProjection (planes i) (0 : E) : E)‖ ≤ s) →
          (∀ h ∈ U, ∀ i ∈ J, Fb (R h) ∈ tsupport (φ i) →
            ContMDiffAt I 𝓘(ℝ, ℝ) 1 (φ i) (Fb (R h))) →
          (∀ h ∈ U, ∀ i ∈ J, 0 ≤ φ i (Fb (R h))) →
          (∀ h ∈ U, ∑ i ∈ J, φ i (Fb (R h)) ≤ 1) →
          (∀ h ∈ U,
            s * (∑ i ∈ J, ‖fderiv ℝ (fun w => φ i (Fb w)) (R h)‖) ≤ M₀) →
          (∀ h ∈ U, ∀ i ∈ J, Fb (R h) ∈ tsupport (φ i) →
            let F := (A i).symm.toAffineIsometryEquiv.trans
              (AffineIsometryEquiv.constVAdd ℝ E (a i))
            ‖Horz.starProjection -
              ((planes i).map F.toAffineIsometry.toAffineMap).direction.starProjection‖ ≤ γ) →
          (∀ h ∈ U, ∀ i ∈ J, Fb (R h) ∈ tsupport (φ i) →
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
  intro Φ L hsource htarget hforward htotal b hb xi hnear Fb Fi hsrc htgt hFb hFi
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  let a : α → E := fun i => Fb.symm (xi i)
  obtain ⟨A, hAoutside, hprovenance, hpoint⟩ :=
    exists_retained_intrinsic_average_graph_physical_tangent_bounds
      J g p hK hι hinj hsec Φ L hsource htarget hforward htotal
      b hb xi hnear Fb Fi hsrc htgt hFb hFi
  refine ⟨A, hAoutside, hprovenance, ?_⟩
  intro s hs hsρ planes hplanes φ M₀
  let piL : α → E → E := fun i w => (orthogonalProjection (planes i) w : E)
  let P : α → M → M := fun i x => Fi i (piL i ((Fi i).symm x))
  let V : (x : M) → TangentSpace I x := fun x => ∑ i ∈ J, φ i x • L x (P i x)
  let Q : M → M := fun x => expMap (I := I) g x (V x)
  intro Horz q₀ u U γ ε
  let R : Horz → E := fun h => q₀ + (h : E) + (u h : E)
  let f : Horz → M := fun h => Fb (R h)
  intro hu hγ hε hz hclose hoff hφ ha hsum hcut hgap hres hh hheight hslope
  let c := γ ^ 2 + γ * ε + M₀ * (1 + ε) * (2 * γ ^ 2 + γ * ε)
  let η := ε + γ + γ ^ 2 * ε + M₀ * (1 + ε) * (2 * γ + (1 + γ ^ 2) * ε)
  let omega := 2 * c + c ^ 2 + ε ^ 2 + η ^ 2 +
    300000 * (1 + M₀) * K ^ 2 * s ^ 2
  let δ := (2 / 5 : ℝ) * (K ^ 2 * (12 * s) ^ 2)
  let Λ := (1 + δ) * (1 + omega) / (1 - δ)
  intro hsmall S hS
  have hdata (x : Horz) (hx : x ∈ U) :=
    hpoint s hs hsρ planes φ M₀ Horz q₀ u x γ ε
      (hu x hx) hγ hε (hz x hx) (hclose x hx) (hoff x hx) (hφ x hx)
      (ha x hx) (hsum x hx) (hcut x hx) (hgap x hx) (hres x hx)
      (hh x hx) (hheight x hx) (hslope x hx) hsmall
  have hphysical (x : Horz) (hx : x ∈ U) :
      R x ∈ Fb.source ∧ Q (f x) ∈ Fb.target ∧
      ContMDiffAt 𝓘(ℝ, Horz) I 1 f x ∧
      ContMDiffAt 𝓘(ℝ, Horz) I 1 (Q ∘ f) x ∧
      Function.Injective (mfderiv 𝓘(ℝ, Horz) I f x) ∧
      ∀ v : Horz,
        Real.sqrt (g.inner (Q (f x)) (mfderiv 𝓘(ℝ, Horz) I (Q ∘ f) x v)
          (mfderiv 𝓘(ℝ, Horz) I (Q ∘ f) x v)) ≤
        Λ * Real.sqrt (g.inner (f x) (mfderiv 𝓘(ℝ, Horz) I f x v)
          (mfderiv 𝓘(ℝ, Horz) I f x v)) := by
    obtain ⟨_, _, _, hsrcx, _, htgtx, _, hf, hQf, hfi, hbound, _⟩ := hdata x hx
    exact ⟨hsrcx, htgtx, hf, hQf, hfi, hbound⟩
  have hucont : ContinuousOn u U :=
    fun x hx => (hu x hx).continuousAt.continuousWithinAt
  have hemb : Topology.IsEmbedding (fun x : U => f x) :=
    Horz.isEmbedding_chart_normalGraph_restrict q₀ Fb.toOpenPartialHomeomorph
      hucont (fun x hx => (hphysical x hx).1)
  have htargetC : Fb.target ⊆ connectedComponentOpen (I := I) b := by
    rw [htgt]
    intro y hy
    have hball := image_riemannianBall_restrictOpen_connectedComponent
      g b (connectedComponentPoint (I := I) b) (2 * ρ)
    change y ∈ riemannianBallOf g b (2 * ρ) at hy
    change (Subtype.val : connectedComponentOpen (I := I) b → M) ''
      riemannianBallOf (g.restrictOpen (connectedComponentOpen (I := I) b))
        (connectedComponentPoint (I := I) b) (2 * ρ) =
          riemannianBallOf g b (2 * ρ) at hball
    rw [← hball] at hy
    obtain ⟨yC, _hyC, rfl⟩ := hy
    exact yC.property
  have hfcomponent : f '' U ⊆ connectedComponentOpen (I := I) b := by
    rintro _ ⟨x, hx, rfl⟩
    exact htargetC (Fb.map_source ((hphysical x hx).1))
  have hQcomponent : Q '' (f '' U) ⊆ connectedComponentOpen (I := I) b := by
    rintro _ ⟨y, ⟨x, hx, rfl⟩, rfl⟩
    exact htargetC ((hphysical x hx).2.1)
  have hΛ_or_empty : 0 ≤ Λ ∨ U = ∅ := by
    by_cases hU : U.Nonempty
    · obtain ⟨x, hx⟩ := hU
      obtain ⟨hδ, hδbound, homega, _⟩ := hdata x hx
      change 0 ≤ δ at hδ
      change δ ≤ 1 / 10240 at hδbound
      change 0 ≤ omega at homega
      left
      change 0 ≤ (1 + δ) * (1 + omega) / (1 - δ)
      exact div_nonneg (by positivity) (by linarith)
    · exact Or.inr (Set.not_nonempty_iff_eq_empty.mp hU)
  let Λn : ℝ≥0 := Real.toNNReal Λ
  have hbound (x : Horz) (hx : x ∈ U) (v : Horz) :
      Real.sqrt (g.inner (Q (f x)) (mfderiv 𝓘(ℝ, Horz) I (Q ∘ f) x v)
        (mfderiv 𝓘(ℝ, Horz) I (Q ∘ f) x v)) ≤
      (Λn : ℝ) * Real.sqrt (g.inner (f x) (mfderiv 𝓘(ℝ, Horz) I f x v)
        (mfderiv 𝓘(ℝ, Horz) I f x v)) := by
    rcases hΛ_or_empty with hΛ | hU
    · simpa only [Λn, Real.coe_toNNReal Λ hΛ] using
        (hphysical x hx).2.2.2.2.2 v
    · simp only [hU, Set.mem_empty_iff_false] at hx
  have hmass := original_spherical_image_le_of_ambient_embedded_immersion
    g b hemb (fun x hx => (hphysical x hx).2.2.1)
      (fun x hx => (hphysical x hx).2.2.2.1)
      (fun x hx => (hphysical x hx).2.2.2.2.1)
      hfcomponent hQcomponent Λn hbound S hS
  simpa only [Λn, ENNReal.ofReal] using hmass

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

end

/-! # Old-image mass for the already retained transport

Raw radial provenance identifies the mass producer's isometry with
the supplied one. The graph and mass proofs need no new witness.

Source: Chow--Jiang--Naber, Chapter6,
c:reifenberg:intrinsic_full_old_mass, working revision V201.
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

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The sharp old-physical-image estimate holds for any supplied family with
actual radial parallel-transport provenance and the same outside convention.
The fine-data hypotheses and exact mass factor are those of the existing
geometric producer; no graph or mass conclusion is an input. -/
theorem intrinsic_average_graph_old_spherical_image_bound_of_parallel_transport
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
        ∀ A : α → E ≃ₗᵢ[ℝ] E,
          (∀ i, i ∉ J → A i = LinearIsometryEquiv.refl ℝ E) →
          (∀ i ∈ J, ∀ w : E,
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
          ∀ (planes : α → AffineSubspace ℝ E) [∀ i, Nonempty (planes i)],
          ∀ (φ : α → M → ℝ) (M₀ : ℝ),
          let piL : α → E → E := fun i w => (orthogonalProjection (planes i) w : E)
          let P : α → M → M := fun i x => Fi i (piL i ((Fi i).symm x))
          let V : (x : M) → TangentSpace I x :=
            fun x => ∑ i ∈ J, φ i x • L x (P i x)
          let Q : M → M := fun x => expMap (I := I) g x (V x)
          let ell : α → E → E :=
            fun i w => a i + (A i).symm (piL i (A i (w - a i)))
          ∀ (Horz : Submodule ℝ E) (q₀ : E) (u : Horz → Horzᗮ)
            (U : Set Horz) (γ ε : ℝ),
          let R : Horz → E := fun h => q₀ + (h : E) + (u h : E)
          (∀ h ∈ U, ContDiffAt ℝ 1 u h) → 0 ≤ γ → 0 ≤ ε →
          (∀ h ∈ U, R h ∈ closedBall (0 : E) s) →
          (∀ h ∈ U, ∀ i ∈ J, Fb (R h) ∈ tsupport (φ i) →
            riemannianEDistOf g b (xi i) ≤ ENNReal.ofReal s) →
          (∀ h ∈ U, ∀ i ∈ J, Fb (R h) ∈ tsupport (φ i) →
            ‖(orthogonalProjection (planes i) (0 : E) : E)‖ ≤ s) →
          (∀ h ∈ U, ∀ i ∈ J, Fb (R h) ∈ tsupport (φ i) →
            ContMDiffAt I 𝓘(ℝ, ℝ) 1 (φ i) (Fb (R h))) →
          (∀ h ∈ U, ∀ i ∈ J, 0 ≤ φ i (Fb (R h))) →
          (∀ h ∈ U, ∑ i ∈ J, φ i (Fb (R h)) ≤ 1) →
          (∀ h ∈ U,
            s * (∑ i ∈ J, ‖fderiv ℝ (fun w => φ i (Fb w)) (R h)‖) ≤ M₀) →
          (∀ h ∈ U, ∀ i ∈ J, Fb (R h) ∈ tsupport (φ i) →
            let F := (A i).symm.toAffineIsometryEquiv.trans
              (AffineIsometryEquiv.constVAdd ℝ E (a i))
            ‖Horz.starProjection -
              ((planes i).map F.toAffineIsometry.toAffineMap).direction.starProjection‖ ≤ γ) →
          (∀ h ∈ U, ∀ i ∈ J, Fb (R h) ∈ tsupport (φ i) →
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
  intro Φ L hsource htarget hforward htotal b hb xi hnear Fb Fi hsrc htgt hFb hFi
    A hAoutside hA
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  have hmax : 0 < max (1 : ℝ) K := lt_max_of_lt_left zero_lt_one
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  obtain ⟨B, hBoutside, hBprovenance, hmass⟩ :=
    exists_retained_intrinsic_average_graph_old_spherical_image_bound
      J g p hK hι hinj hsec Φ L hsource htarget hforward htotal
      b hb xi hnear Fb Fi hsrc htgt hFb hFi
  have hAB : A = B := by
    funext i
    by_cases hi : i ∈ J
    · have hxi : xi i ∈ Fb.target := by
        rw [htgt]
        exact (hnear i hi).trans_lt
          ((ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 2 * ρ)).mpr (by linarith))
      exact normal_chart_parallel_transport_isometry_eq g b (xi i)
        Fb hsrc hFb hxi (A i) (B i) (hA i hi) (hBprovenance i hi).1
    · exact (hAoutside i hi).trans (hBoutside i hi).symm
  subst B
  exact hmass

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end
