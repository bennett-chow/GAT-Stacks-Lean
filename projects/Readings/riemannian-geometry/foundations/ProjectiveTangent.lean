import DifferentialGeometry.Topology.ProjectiveSpace.Manifold
import DifferentialGeometry.Topology.ProjectiveSpace.Projectivization
import DifferentialGeometry.Topology.ProjectiveSpace.SphereQuotient
import DifferentialGeometry.Analysis.Integration.RadialIntegralSmoothness
import DifferentialGeometry.Geometry.Connection.ParallelTransport.AffineReparam
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.DerivationBundle

/-!
# Real projective space, point derivations and the differential

Foundations of Riemannian Geometry. Hicks §§1.3–1.5, Lemma 1.1 and Theorem 1.2.
Lean 4.35.0-rc3. DifferentialGeometry 10ddf1ae376ca4679fbeca5631e37de9f1a32342.
Mathlib c55e6e786f49471c72fbddbec5415808896aec1e.
-/

noncomputable section
open DifferentialGeometry Set Filter Metric Topology
open scoped ContDiff Manifold

namespace ProjectiveTangent

/-- Real Euclidean space with n coordinates, numbered by Fin n. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
/-- Real projective n-space, the lines through zero in dimension n + 1. -/
abbrev RP (n : ℕ) := RealProjectiveSpace (E (n+1))

section Projective

variable (n : ℕ)
local instance : Fact (Module.finrank ℝ (E (n+1)) = n+1) := ⟨by simp [E]⟩

theorem antipodal_fibers (x y : sphere (0 : E (n+1)) 1) :
    realProjectiveSpaceQuotientMap x = realProjectiveSpaceQuotientMap y ↔
      x = y ∨ (x : E (n+1)) = -(y : E (n+1)) :=
  realProjectiveSpaceQuotientMap_eq_iff

theorem quotient_to_lines :
    ∃ h : RP n ≃ₜ Projectivization ℝ (E (n+1)),
      ∀ x, h (realProjectiveSpaceQuotientMap x) = ProjectiveSpace.sphereProjection x := by
  let e : RP n ≃ Projectivization ℝ (E (n+1)) := realProjectiveSpaceEquivProjectivization
  have hc : Continuous e := by
    apply realProjectiveSpaceQuotientMap_isOpenQuotientMap.isQuotientMap.continuous_iff.mpr
    exact ProjectiveSpace.continuous_sphereProjection
  exact ⟨hc.homeoOfEquivCompactToT2, fun _ => rfl⟩

theorem projective_manifold :
    T2Space (RP n) ∧ SecondCountableTopology (RP n) ∧ CompactSpace (RP n) ∧
    IsManifold (𝓡 n) ∞ (RP n) ∧
    IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (realProjectiveSpaceQuotientMap (E := E (n+1))) :=
  ⟨inferInstance, realProjectiveSpaceQuotientMap_isOpenQuotientMap.secondCountableTopology,
    inferInstance, inferInstance, realProjectiveSpaceQuotientMap_isLocalDiffeomorph⟩

end Projective

variable {n : ℕ}

-- Average the whole linear differential along the segment from 0 to v.
theorem radial_factorization {F : E n → ℝ} {r : ℝ} (hr : 0 < r)
    (hF : ContDiffOn ℝ ∞ F (ball 0 r)) :
    ∃ A : E n → E n →L[ℝ] ℝ, ContDiffOn ℝ ∞ A (ball 0 r) ∧
      A 0 = fderiv ℝ F 0 ∧ ∀ v ∈ ball 0 r, F v = F 0 + A v v := by
  have hD := (contDiffOn_infty_iff_fderiv_of_isOpen isOpen_ball).mp hF |>.2
  have hs := (convex_ball (0 : E n) r).starConvex (mem_ball_self hr)
  refine ⟨Integral.radialIntegral 0 (fderiv ℝ F),
    Integral.contDiffOn_radialIntegral ⊤ 0 isOpen_ball hs hD, by simp [Integral.radialIntegral_zero], ?_⟩
  intro v hv
  have hm : MapsTo (fun t : ℝ => t • v) (uIcc 0 1) (ball 0 r) := by
    rw [uIcc_of_le zero_le_one]
    intro t ht
    simpa using hs hv (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hc : ContinuousOn (fun t : ℝ => fderiv ℝ F (t • v)) (uIcc 0 1) :=
    hD.continuousOn.comp (continuous_id.smul continuous_const).continuousOn hm
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => F (s • v)) (fderiv ℝ F (t • v) v) t := by
    intro t ht
    have hl : HasDerivAt (fun s : ℝ => s • v) v t := by
      simpa using (hasDerivAt_id' t).smul_const v
    exact ((hF.contDiffAt (isOpen_ball.mem_nhds (hm ht))).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt t hl
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (hc.clm_apply continuousOn_const).intervalIntegrable
  simp only [Integral.radialIntegral, pow_zero, one_smul,
    ContinuousLinearMap.intervalIntegral_apply hc.intervalIntegrable v, he, zero_smul]
  ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
local notation "Iₘ" => 𝓘(ℝ, E n)

/-- Representatives of smooth germs. A neighborhood can be shrunk to its interior. -/
def tests (n : ℕ) {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M] (p : M) :
    Subalgebra ℝ (M → ℝ) where
  carrier := {f | ∃ s ∈ 𝓝 p, ContMDiffOn 𝓘(ℝ, E n) 𝓘(ℝ) ∞ f s}
  add_mem' := by
    rintro f g ⟨s, hs, hf⟩ ⟨t, ht, hg⟩
    exact ⟨_, inter_mem hs ht, (hf.mono inter_subset_left).add (hg.mono inter_subset_right)⟩
  mul_mem' := by
    rintro f g ⟨s, hs, hf⟩ ⟨t, ht, hg⟩
    exact ⟨_, inter_mem hs ht, (hf.mono inter_subset_left).mul (hg.mono inter_subset_right)⟩
  algebraMap_mem' c := ⟨_, univ_mem, contMDiffOn_const (c := c)⟩

variable {p : M}

/-- Linear maps on representatives that descend to germs and obey Leibniz at p. -/
def tangent (n : ℕ) {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M] (p : M) :
    Submodule ℝ (↥(tests n p) →ₗ[ℝ] ℝ) where
  carrier := {X | (∀ f g : tests n p, (f : M → ℝ) =ᶠ[𝓝 p] g → X f = X g) ∧
    ∀ f g : tests n p, X (f*g) = f.val p * X g + g.val p * X f}
  zero_mem' := by simp
  add_mem' := by
    rintro X Y ⟨hX, lX⟩ ⟨hY, lY⟩
    constructor
    · intro f g h
      simp only [LinearMap.add_apply, hX f g h, hY f g h]
    · intro f g
      simp only [LinearMap.add_apply, lX, lY]
      ring
  smul_mem' := by
    rintro a X ⟨hX, lX⟩
    constructor
    · intro f g h
      simp only [LinearMap.smul_apply, hX f g h]
    · intro f g
      simp only [LinearMap.smul_apply, smul_eq_mul, lX]
      ring

theorem kills_constants (X : tangent n p) (c : ℝ) :
    X.val (algebraMap ℝ ↥(tests n p) c) = 0 := by
  have h := X.property.2 1 1
  change X.val (1*1) = 1 * X.val 1 + 1 * X.val 1 at h
  rw [one_mul, one_mul] at h
  have h1 : X.val 1 = 0 := by linarith
  rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero]

/-- A chart in the maximal smooth atlas whose domain contains p. -/
structure Chart (n : ℕ) {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M] (p : M) where
  /-- The coordinate map and its local inverse on the chart image. -/
  e : OpenPartialHomeomorph M (E n)
  atlas : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M
  mem : p ∈ e.source

variable (C : Chart n p)

/-- Coordinates relative to the coordinates of p. Only values in the chart are used. -/
def offset (q : M) := C.e q - C.e p
/-- Map v back to the manifold when its translate by the coordinates of p lies in the chart image. -/
def back (v : E n) := C.e.symm (C.e p + v)
/-- A local test in coordinates centered at p, used near zero. -/
def readIn (f : ↥(tests n p)) (v : E n) := f.val (back C v)

@[simp] theorem offset_self : offset C p = 0 := sub_self _
@[simp] theorem back_zero : back C 0 = p := by simp [back, C.e.left_inv C.mem]

private theorem back_tendsto : Tendsto (back C) (𝓝 0) (𝓝 p) := by
  have hc : ContinuousAt (back C) 0 :=
    (C.e.symm.continuousAt (by simpa using C.e.map_source C.mem)).comp
      (continuousAt_const.add continuousAt_id)
  simpa using hc.tendsto

private theorem offset_smooth : ContMDiffOn Iₘ 𝓘(ℝ, E n) ∞ (offset C) C.e.source :=
  (contMDiffOn_of_mem_maximalAtlas C.atlas).sub contMDiffOn_const

private theorem local_read (f : ↥(tests n p)) :
    ∃ r > 0, ContDiffOn ℝ ∞ (readIn C f) (ball 0 r) := by
  obtain ⟨s, hs, hf⟩ := f.property
  have ht : (fun v => C.e p + v) ⁻¹' C.e.target ∈ 𝓝 (0 : E n) :=
    (continuousAt_const.add continuousAt_id).preimage_mem_nhds
      (C.e.open_target.mem_nhds (by simpa using C.e.map_source C.mem))
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp (inter_mem ht (back_tendsto C hs))
  refine ⟨r, hr, contMDiffOn_iff_contDiffOn.mp (hf.comp ?_ (fun _ hv => (h hv).2))⟩
  exact (contMDiffOn_symm_of_mem_maximalAtlas C.atlas).comp
    (contMDiffOn_const.add contMDiffOn_id) (fun _ hv => (h hv).1)

private theorem read_deriv (f : ↥(tests n p)) : DifferentiableAt ℝ (readIn C f) 0 := by
  obtain ⟨_, hr, hf⟩ := local_read C f
  exact (hf.contDiffAt (ball_mem_nhds _ hr)).differentiableAt (by simp)

/-- The i-th unit coordinate vector in the Euclidean model. -/
def axis (i : Fin n) : E n := (EuclideanSpace.basisFun (Fin n) ℝ) i

/-- The ith coordinate partial derivative, evaluated in centered coordinates. -/
def coordinateVector (i : Fin n) : tangent n p := by
  let D : ↥(tests n p) →ₗ[ℝ] ℝ :=
    { toFun := fun f => fderiv ℝ (readIn C f) 0 (axis i)
      map_add' := by
        intro f g
        change fderiv ℝ (readIn C f + readIn C g) 0 (axis i) = _
        rw [((read_deriv C f).hasFDerivAt.add (read_deriv C g).hasFDerivAt).fderiv]
        rfl
      map_smul' := by
        intro a f
        change fderiv ℝ (a • readIn C f) 0 (axis i) = _
        rw [((read_deriv C f).hasFDerivAt.const_smul a).fderiv]
        rfl }
  refine ⟨D, ?_, ?_⟩
  · intro f g h
    have he : readIn C f =ᶠ[𝓝 0] readIn C g := (back_tendsto C).eventually h
    exact congrArg (fun L : E n →L[ℝ] ℝ => L (axis i)) he.fderiv_eq
  · intro f g
    change fderiv ℝ (readIn C f * readIn C g) 0 (axis i) = _
    rw [((read_deriv C f).hasFDerivAt.mul (read_deriv C g).hasFDerivAt).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul,
      show readIn C f 0 = f.val p by simp [readIn], show readIn C g 0 = g.val p by simp [readIn]]
    rfl

/-- The i-th coordinate function minus its value at p, as a local test. -/
def centered (i : Fin n) : tests n p :=
  ⟨fun q => offset C q i, C.e.source, C.e.open_source.mem_nhds C.mem,
    (contMDiffOn_iff_contDiffOn.mpr ((EuclideanSpace.proj i (𝕜 := ℝ)).contDiff.contDiffOn (s := Set.univ))).comp
      (offset_smooth C) (fun _ _ => mem_univ _)⟩

theorem coordinate_delta (i j : Fin n) :
    (coordinateVector C i).val (centered C j) = if i = j then 1 else 0 := by
  have he : readIn C (centered C j) =ᶠ[𝓝 0] ⇑(EuclideanSpace.proj j (𝕜 := ℝ)) := by
    have ht : (fun v => C.e p + v) ⁻¹' C.e.target ∈ 𝓝 (0 : E n) :=
      (continuousAt_const.add continuousAt_id).preimage_mem_nhds
        (C.e.open_target.mem_nhds (by simpa using C.e.map_source C.mem))
    filter_upwards [ht] with v hv
    change (C.e (C.e.symm (C.e p + v)) - C.e p) j = v j
    rw [C.e.right_inv hv, add_sub_cancel_left]
  change fderiv ℝ (readIn C (centered C j)) 0 (axis i) = _
  rw [he.fderiv_eq, ContinuousLinearMap.fderiv]
  simp [axis, eq_comm]

theorem local_factorization (f : tests n p) :
    ∃ g : Fin n → tests n p, (∀ i, (g i).val p = (coordinateVector C i).val f) ∧
      f.val =ᶠ[𝓝 p] (algebraMap ℝ ↥(tests n p) (f.val p) + ∑ i, centered C i * g i).val := by
  obtain ⟨r, hr, hf⟩ := local_read C f
  obtain ⟨A, hA, h0, hF⟩ := radial_factorization hr hf
  have hU := C.e.open_source.mem_nhds C.mem
  have hb : offset C ⁻¹' ball 0 r ∈ 𝓝 p :=
    ((offset_smooth C).continuousOn.continuousAt hU).preimage_mem_nhds
      (by rw [offset_self]; exact ball_mem_nhds _ hr)
  let g : Fin n → tests n p := fun i =>
    ⟨fun q => A (offset C q) (axis i), _, inter_mem hU hb,
      (contMDiffOn_iff_contDiffOn.mpr (hA.clm_apply (contDiffOn_const (c := axis i)))).comp
        ((offset_smooth C).mono inter_subset_left) (fun _ hx => hx.2)⟩
  refine ⟨g, ?_, ?_⟩
  · intro i
    change A (offset C p) (axis i) = fderiv ℝ (readIn C f) 0 (axis i)
    rw [offset_self, h0]
  · filter_upwards [hU, hb] with q hq hq'
    have hh := hF (offset C q) hq'
    have hback : back C (offset C q) = q := by
      simp [back, offset, C.e.left_inv hq]
    have hs : ∑ i, offset C q i • axis i = offset C q :=
      (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr _
    have ha := congrArg (A (offset C q)) hs
    simp only [map_sum, map_smul, smul_eq_mul] at ha
    simp only [readIn, hback, back_zero, ← ha] at hh
    change f.val q = f.val p + (∑ i, centered C i * g i : tests n p).val q
    rw [show (∑ i, centered C i * g i : tests n p).val =
      ∑ i, (centered C i * g i).val from map_sum (tests n p).val _ _, Finset.sum_apply]
    exact hh

theorem coordinate_formula (X : tangent n p) (f : tests n p) :
    X.val f = ∑ i, X.val (centered C i) * (coordinateVector C i).val f := by
  obtain ⟨g, hg, he⟩ := local_factorization C f
  rw [X.property.1 _ _ he, map_add, kills_constants, zero_add, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (centered C i).val p = 0 := by simp [centered]
  rw [X.property.2, h, zero_mul, zero_add, hg, mul_comm]

theorem coordinate_expansion (X : tangent n p) :
    X = ∑ i, X.val (centered C i) • coordinateVector C i := by
  apply Subtype.ext
  rw [show (∑ i, X.val (centered C i) • coordinateVector C i : tangent n p).val =
    ∑ i, (X.val (centered C i) • coordinateVector C i : tangent n p).val from
      map_sum (tangent n p).subtype _ _]
  apply LinearMap.ext
  intro f
  rw [LinearMap.sum_apply]
  exact coordinate_formula C X f

/-- The column of values of a derivation on the centered coordinates. -/
def components : ↥(tangent n p) →ₗ[ℝ] (Fin n → ℝ) where
  toFun X i := X.val (centered C i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem components_bijective : Function.Bijective (components C) := by
  have hinj : Function.Injective (components C) := by
    intro X Y h
    rw [coordinate_expansion C X, coordinate_expansion C Y]
    exact Finset.sum_congr rfl (fun i _ => congrArg (fun a : ℝ => a • coordinateVector C i)
      (congrFun h i))
  have hsum (a : Fin n → ℝ) :
      components C (∑ i, a i • coordinateVector C i) = a := by
    rw [map_sum]
    funext j
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    change ∑ i, a i * (coordinateVector C i).val (centered C j) = _
    simp [coordinate_delta]
  exact ⟨hinj, fun a => ⟨_, hsum a⟩⟩

theorem coordinate_basis :
    ∃ b : Module.Basis (Fin n) ℝ ↥(tangent n p), ∀ i, b i = coordinateVector C i := by
  let L := LinearEquiv.ofBijective (components C) (components_bijective C)
  refine ⟨(Pi.basisFun ℝ (Fin n)).map L.symm, fun i => ?_⟩
  rw [Module.Basis.map_apply, LinearEquiv.symm_apply_eq]
  funext j
  change (Pi.basisFun ℝ (Fin n) i) j = (coordinateVector C i).val (centered C j)
  simp [coordinate_delta, Pi.single_apply, eq_comm]

theorem tangent_dimension [IsManifold Iₘ ∞ M] (p : M) :
    Module.finrank ℝ ↥(tangent n p) = n := by
  let B : Chart n p := ⟨chartAt (E n) p, IsManifold.chart_mem_maximalAtlas p,
    mem_chart_source (E n) p⟩
  obtain ⟨b, _⟩ := coordinate_basis B
  simpa using Module.finrank_eq_card_basis b

theorem tangent_equivalence [IsManifold Iₘ ∞ M] :
    ∃ L : ↥(tangent n p) ≃ₗ[ℝ] TangentSpace Iₘ p, ∀ X i,
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (C.e p)
        (mfderiv Iₘ Iₘ C.e p (L X))) i = X.val (centered C i) := by
  obtain ⟨forward, inverse⟩ :=
    (IsManifold.mem_maximalAtlas_iff_contMDiffOn (I := Iₘ) (n := ∞) C.e).mp C.atlas
  have h : IsLocalDiffeomorphAt Iₘ Iₘ ∞ C.e p :=
    ⟨⟨C.e.toPartialEquiv, C.e.open_source, C.e.open_target, forward, inverse⟩,
      C.mem, fun _ _ => rfl⟩
  obtain ⟨D, hD⟩ := h.isInvertible_mfderiv (by simp)
  let W := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (C.e p)).trans
    (EuclideanSpace.equiv (Fin n) ℝ)
  let K := LinearEquiv.ofBijective (components C) (components_bijective C)
  refine ⟨K.trans (D.trans W).symm.toLinearEquiv, fun X i => ?_⟩
  rw [← hD]
  exact congrFun ((D.trans W).apply_symm_apply (K X)) i

end ProjectiveTangent

/-! ## The differential of a smooth map (Hicks §1.4)

Use the same tests, point derivations and coordinate vectors as above. Dimensions
of the three manifolds are independent. A test only has to be smooth near its point.
-/

namespace ProjectiveTangent

variable {n k l : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (E k) N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace (E l) P]
  {F : M → N} {G : N → P}

local notation "I₁" => 𝓘(ℝ, E n)
local notation "I₂" => 𝓘(ℝ, E k)
local notation "I₃" => 𝓘(ℝ, E l)

/-- Pull a local test back along F. Its domain near p comes from continuity. -/
def pullTest (hF : ContMDiff I₁ I₂ ∞ F) (p : M) :
    ↥(tests k (F p)) →ₐ[ℝ] ↥(tests n p) where
  toFun g := by
    refine ⟨g.val ∘ F, ?_⟩
    obtain ⟨s, hs, hg⟩ := g.property
    exact ⟨F ⁻¹' s, hF.continuous.continuousAt.preimage_mem_nhds hs,
      hg.comp hF.contMDiffOn (fun _ hx => hx)⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

/-- The differential on point derivations. -/
def differential (hF : ContMDiff I₁ I₂ ∞ F) (p : M) :
    ↥(tangent n p) →ₗ[ℝ] ↥(tangent k (F p)) where
  toFun X := by
    refine ⟨X.val.comp (pullTest hF p).toLinearMap, ?_, ?_⟩
    · intro g h e
      exact X.property.1 _ _ (hF.continuous.continuousAt.tendsto.eventually e)
    · intro g h
      exact X.property.2 (pullTest hF p g) (pullTest hF p h)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem differential_apply (hF : ContMDiff I₁ I₂ ∞ F) (p : M)
    (X : tangent n p) (g : tests k (F p)) :
    (differential hF p X).val g = X.val (pullTest hF p g) := rfl

theorem differential_comp (hG : ContMDiff I₂ I₃ ∞ G) (hF : ContMDiff I₁ I₂ ∞ F) (p : M) :
    differential (hG.comp hF) p = (differential hG (F p)).comp (differential hF p) := by
  apply LinearMap.ext
  intro X
  apply Subtype.ext
  apply LinearMap.ext
  intro h
  rfl

theorem differential_id (p : M) :
    differential (contMDiff_id : ContMDiff I₁ I₁ ∞ (@id M)) p = LinearMap.id := by
  apply LinearMap.ext
  intro X
  rfl

private theorem test_ext {p : M} {X Y : tangent n p} (h : ∀ f : tests n p, X.val f = Y.val f) :
    X = Y :=
  Subtype.ext (LinearMap.ext h)

theorem differential_const (p : M) (q : N) :
    differential (contMDiff_const : ContMDiff I₁ I₂ ∞ (fun _ : M => q)) p = 0 := by
  apply LinearMap.ext
  intro X
  apply test_ext
  intro g
  exact kills_constants X (g.val q)

variable {p : M} (C : Chart n p)

/-- This choice is specified on every basis vector by coordinate_basis. -/
def coordinateBasis : Module.Basis (Fin n) ℝ ↥(tangent n p) :=
  (coordinate_basis C).choose

theorem coordinate_repr (X : tangent n p) (i : Fin n) :
    (coordinateBasis C).repr X i = X.val (centered C i) := by
  have h : ∀ j, coordinateBasis C j = coordinateVector C j :=
    (coordinate_basis C).choose_spec
  conv_lhs => rw [coordinate_expansion C X]
  simp [← h, map_sum, Finsupp.finsetSum_apply,
    Module.Basis.repr_self, Finsupp.single_apply]

private theorem test_deriv (f : tests n p) :
    DifferentiableAt ℝ (f.val ∘ C.e.symm) (C.e p) := by
  obtain ⟨s, hs, hf⟩ := f.property
  have hg := hf.contMDiffAt hs
  have hi := (contMDiffOn_symm_of_mem_maximalAtlas C.atlas).contMDiffAt
    (C.e.open_target.mem_nhds (C.e.map_source C.mem))
  exact mdifferentiableAt_iff_differentiableAt.mp
    ((hg.comp_of_eq hi (C.e.left_inv C.mem)).mdifferentiableAt (by simp))

theorem coordinate_partial (f : tests n p) (i : Fin n) :
    (coordinateVector C i).val f = fderiv ℝ (f.val ∘ C.e.symm) (C.e p) (axis i) := by
  have ha := (hasFDerivAt_id (𝕜 := ℝ) (0 : E n)).const_add (C.e p)
  have hb := (test_deriv C f).hasFDerivAt
  have hb' : HasFDerivAt (f.val ∘ C.e.symm) (fderiv ℝ (f.val ∘ C.e.symm) (C.e p))
      (C.e p + id (0 : E n)) := by simpa using hb
  have hd := hb'.comp (0 : E n) ha
  change fderiv ℝ (readIn C f) 0 (axis i) = _
  exact DFunLike.congr_fun hd.fderiv (axis i)

/-- The ordinary coordinate expression, used only near the point C.e p. -/
def inCharts (F : M → N) (D : Chart k (F p)) : E n → E k :=
  D.e ∘ F ∘ C.e.symm

/-- Row j is the target coordinate. Column i is the source direction. -/
def jacobian (F : M → N) (D : Chart k (F p)) : Matrix (Fin k) (Fin n) ℝ :=
  Matrix.of fun j i => fderiv ℝ (inCharts C F D) (C.e p) (axis i) j

variable (D : Chart k (F p))

private theorem inCharts_deriv (hF : ContMDiff I₁ I₂ ∞ F) :
    DifferentiableAt ℝ (inCharts C F D) (C.e p) := by
  have hi := (contMDiffOn_symm_of_mem_maximalAtlas C.atlas).contMDiffAt
    (C.e.open_target.mem_nhds (C.e.map_source C.mem))
  have ho := contMDiffAt_of_mem_maximalAtlas D.atlas D.mem
  have he : (F ∘ C.e.symm) (C.e p) = F p := by simp [C.e.left_inv C.mem]
  exact mdifferentiableAt_iff_differentiableAt.mp
    ((ho.comp_of_eq ((hF _).comp _ hi) he).mdifferentiableAt (by simp))

theorem jacobian_entry (hF : ContMDiff I₁ I₂ ∞ F) (j : Fin k) (i : Fin n) :
    (differential hF p (coordinateVector C i)).val (centered D j) =
      jacobian C F D j i := by
  rw [differential_apply, coordinate_partial]
  let π : E k →L[ℝ] ℝ := EuclideanSpace.proj j
  have hd := (π.hasFDerivAt.comp (C.e p) (inCharts_deriv C D hF).hasFDerivAt).sub_const
    (D.e (F p) j)
  exact DFunLike.congr_fun hd.fderiv (axis i)

theorem differential_matrix (hF : ContMDiff I₁ I₂ ∞ F) :
    LinearMap.toMatrix (coordinateBasis C) (coordinateBasis D) (differential hF p) =
      jacobian C F D := by
  ext j i
  rw [LinearMap.toMatrix_apply, coordinate_repr]
  have h : coordinateBasis C i = coordinateVector C i := (coordinate_basis C).choose_spec i
  rw [h, jacobian_entry C D hF]

private theorem components_repr (X : tangent n p) :
    components C X = ⇑((coordinateBasis C).repr X) :=
  funext fun i => (coordinate_repr C X i).symm

theorem differential_components (hF : ContMDiff I₁ I₂ ∞ F) (X : tangent n p) :
    components D (differential hF p X) = (jacobian C F D).mulVec (components C X) := by
  rw [components_repr D, components_repr C, ← differential_matrix C D hF, LinearMap.toMatrix_mulVec_repr]

theorem jacobian_comp (B : Chart l (G (F p))) (hG : ContMDiff I₂ I₃ ∞ G)
    (hF : ContMDiff I₁ I₂ ∞ F) :
    jacobian C (G ∘ F) B = jacobian D G B * jacobian C F D := by
  rw [← differential_matrix C B (hG.comp hF), differential_comp hG hF p,
    LinearMap.toMatrix_comp _ (coordinateBasis D), differential_matrix D B hG,
    differential_matrix C D hF]

theorem change_of_charts (A : Chart n p) (B : Chart k (F p)) (hF : ContMDiff I₁ I₂ ∞ F) :
    jacobian A F B = jacobian D id B * jacobian C F D * jacobian A id C := by
  have hm := jacobian_comp C D B (G := id) contMDiff_id hF
  have hn := jacobian_comp A C B (F := id) hF contMDiff_id
  change jacobian C F B = _ at hm
  change jacobian A F B = jacobian C F B * jacobian A id C at hn
  rw [hn, hm]

theorem curve_for_vector (X : tangent n p) (A : Chart n p) :
    ∃ γ : ℝ → M, γ 0 = p ∧ (∃ s ∈ 𝓝 (0 : ℝ), ContMDiffOn 𝓘(ℝ) I₁ ∞ γ s) ∧
      ∀ f : tests n p, HasDerivAt (f.val ∘ γ) (X.val f) 0 := by
  let v := ∑ i, X.val (centered A i) • axis i
  let z : ℝ → E n := fun t => A.e p + t • v
  have hz : z 0 = A.e p := by simp [z]
  have hs : ContMDiff 𝓘(ℝ) I₁ ∞ z :=
    contMDiff_iff_contDiff.mpr (contDiff_const.add (contDiff_id.smul contDiff_const))
  refine ⟨A.e.symm ∘ z, by simp only [Function.comp_apply, hz, A.e.left_inv A.mem], ?_, ?_⟩
  · exact ⟨z ⁻¹' A.e.target, hs.continuous.continuousAt.preimage_mem_nhds
      (A.e.open_target.mem_nhds (by rw [hz]; exact A.e.map_source A.mem)),
      (contMDiffOn_symm_of_mem_maximalAtlas A.atlas).comp hs.contMDiffOn (fun _ hx => hx)⟩
  · intro f
    have hd : HasDerivAt z v 0 := by
      simpa [z] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add (A.e p)
    have hu : HasFDerivAt (f.val ∘ A.e.symm)
        (fderiv ℝ (f.val ∘ A.e.symm) (A.e p)) (z 0) := by
      rw [hz]
      exact (test_deriv A f).hasFDerivAt
    have he : fderiv ℝ (f.val ∘ A.e.symm) (A.e p) v = X.val f := by
      rw [coordinate_formula A X f]
      unfold v
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, coordinate_partial]
    rw [← he]
    exact hu.comp_hasDerivAt 0 hd

variable [IsManifold 𝓘(ℝ, E n) ∞ M]

/-- Send a derivation to the vector with the same components in chart C. -/
def realize : ↥(tangent n p) ≃ₗ[ℝ] TangentSpace I₁ p :=
  (tangent_equivalence C).choose

theorem realize_test (X : tangent n p) (f : tests n p) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) (f.val p) (mfderiv I₁ 𝓘(ℝ) f.val p (realize C X)) =
      X.val f := by
  have h : f.val =ᶠ[𝓝 p] (f.val ∘ C.e.symm) ∘ C.e := by
    filter_upwards [C.e.open_source.mem_nhds C.mem] with z hz
    simp only [Function.comp_apply, C.e.left_inv hz]
  have hc := (contMDiffAt_of_mem_maximalAtlas C.atlas C.mem).mdifferentiableAt (by simp)
  rw [h.mfderiv_eq, mfderiv_comp p (test_deriv C f).mdifferentiableAt hc,
    mfderiv_eq_fderiv]
  let v := NormedSpace.fromTangentSpace (𝕜 := ℝ) (C.e p)
    (mfderiv I₁ I₁ C.e p (realize C X))
  change fderiv ℝ (f.val ∘ C.e.symm) (C.e p) v = X.val f
  have hv : ∀ i, v i = X.val (centered C i) := (tangent_equivalence C).choose_spec X
  have he : ∑ i, v i • axis i = v :=
    (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v
  rw [coordinate_formula C X f]
  conv_lhs => rw [← he, map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_smul, smul_eq_mul, hv, coordinate_partial]

include C in
private theorem vector_ext {v w : TangentSpace I₁ p}
    (h : ∀ f : tests n p, mfderiv I₁ 𝓘(ℝ) f.val p v = mfderiv I₁ 𝓘(ℝ) f.val p w) :
    v = w := by
  apply (realize C).symm.injective
  apply test_ext
  intro f
  rw [← realize_test C, ← realize_test C ((realize C).symm w),
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, h]

theorem realize_independent (B : Chart n p) : realize C = realize B := by
  ext X
  apply vector_ext C
  intro f
  apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f.val p)).injective
  rw [realize_test C, realize_test B]

variable [IsManifold 𝓘(ℝ, E k) ∞ N]

theorem realize_differential (hF : ContMDiff I₁ I₂ ∞ F) (X : tangent n p) :
    realize D (differential hF p X) = mfderiv I₁ I₂ F p (realize C X) := by
  apply vector_ext D
  intro g
  apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) (g.val (F p))).injective
  rw [realize_test D, differential_apply, ← realize_test C]
  obtain ⟨s, hs, hg⟩ := g.property
  have hd := (hg.contMDiffAt hs).mdifferentiableAt (by simp)
  have he := mfderiv_comp p hd (hF.mdifferentiable (by simp) p)
  change NormedSpace.fromTangentSpace (𝕜 := ℝ) (g.val (F p))
    (mfderiv I₁ 𝓘(ℝ) (g.val ∘ F) p (realize C X)) = _
  rw [he]
  rfl

open DifferentialGeometry.Geometry.Riemannian.Variation

/-- In Qin's convention the velocity is the image of the real tangent vector 1. -/
theorem velocity_test {γ : ℝ → M} {t : ℝ} (A : Chart n (γ t))
    (hγ : MDifferentiableAt 𝓘(ℝ) I₁ γ t) (f : tests n (γ t)) :
    HasDerivAt (f.val ∘ γ) (((realize A).symm (curveVelocity (I := I₁) γ t)).val f) t := by
  obtain ⟨s, hs, hf⟩ := f.property
  have hd := (hf.contMDiffAt hs).mdifferentiableAt (by simp)
  have he := mfderiv_comp t hd hγ
  rw [mfderiv_eq_fderiv] at he
  rw [← realize_test A, LinearEquiv.apply_symm_apply]
  have h := (mdifferentiableAt_iff_differentiableAt.mp
    (hd.comp t hγ)).hasFDerivAt.hasDerivAt
  have hv := DFunLike.congr_fun he (1 : ℝ)
  change fderiv ℝ (f.val ∘ γ) t 1 =
    NormedSpace.fromTangentSpace (𝕜 := ℝ) (f.val (γ t))
      (mfderiv I₁ 𝓘(ℝ) f.val (γ t) (curveVelocity (I := I₁) γ t)) at hv
  rw [← hv]
  exact h

theorem velocity_map {γ : ℝ → M} {t : ℝ} (A : Chart n (γ t)) (B : Chart k (F (γ t)))
    (hF : ContMDiff I₁ I₂ ∞ F) (hγ : MDifferentiableAt 𝓘(ℝ) I₁ γ t) :
    differential hF (γ t) ((realize A).symm (curveVelocity (I := I₁) γ t)) =
      (realize B).symm (curveVelocity (I := I₂) (F ∘ γ) t) := by
  apply (realize B).injective
  rw [realize_differential A B, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  unfold curveVelocity
  rw [mfderiv_comp t (hF.mdifferentiable (by simp) (γ t)) hγ]
  rfl


/-! ## The two moving coordinate calculations -/

/-- The map used in the magnification and chain rule examples. -/
def shear (z : ℝ × ℝ) : ℝ × ℝ := (z.1, z.2 + z.1^2)

theorem shear_zoom (c a b h : ℝ) (hh : h ≠ 0) :
    h⁻¹ • (shear (c + h*a, 1 + h*b) - shear (c, 1)) =
      (a, b + 2*c*a + h*a^2) := by
  ext <;> simp only [shear, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
    smul_eq_mul] <;> field_simp <;> ring

private theorem straight_rate (a t : ℝ) : HasDerivAt (fun u => 1 + u*a) a t := by
  simpa using ((hasDerivAt_id' t).mul_const a).const_add 1

theorem shear_velocity (a b t : ℝ) :
    HasDerivAt (fun u => shear (1 + u*a, 1 + u*b)) (a, b + 2*(1 + t*a)*a) t := by
  have ha := straight_rate a t
  have hb := straight_rate b t
  simpa [shear, Function.comp_def] using ha.prodMk (hb.add (ha.pow 2))

theorem product_velocity (a b t : ℝ) :
    HasDerivAt (fun u => (1 + u*a) * (1 + u*b + (1 + u*a)^2))
      (a * (1 + t*b + (1 + t*a)^2) + (1 + t*a) * (b + 2*(1 + t*a)*a)) t := by
  have ha := straight_rate a t
  have hb := straight_rate b t
  simpa using! ha.mul (hb.add (ha.pow 2))

end ProjectiveTangent
