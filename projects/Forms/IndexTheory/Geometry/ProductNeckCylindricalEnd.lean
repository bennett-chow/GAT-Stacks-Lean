import IndexTheory.Geometry.ProductNeckDomain
import IndexTheory.Geometry.CylindricalEndMetric
import IndexTheory.DeRham.RelativeFundamentalIntegral
import DifferentialGeometry.Topology.Manifold.SmoothBoundaryAtlas.Interior
import DifferentialGeometry.Topology.Manifold.SmoothBoundaryAtlas.Orientation
import DifferentialGeometry.Topology.Manifold.SmoothBoundaryAtlas.Inclusion
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.OpenCodRestrict
import DifferentialGeometry.Topology.Manifold.InteriorAtlas
import DifferentialGeometry.Topology.Manifold.InverseFunction
import DifferentialGeometry.Geometry.Metric.OpenEmbeddingPullback

/-!
# The cylindrical end of a product-neck domain (APS elongation, layer E0b')

Setting of `ProductNeckDomain`: a domain `K ⊆ M` bounded by a product neck
`c : Y × (-ε, ε) → M`, with a smooth boundary atlas `C`.

* `endReparam ε s = -ε / (1 + eˢ)`: a diffeomorphism `ℝ ≃ (-ε, 0)` (`endReparam_mem`,
  `endReparam_strictMono`, `endReparam_surjOn`, `hasDerivAt_endReparam`);
  `isLocalDiffeomorph_endReparamMap`, `mfderiv_endReparamMap` for `id × endReparam ε`;
  `timeFirstOrientation_map_timeScale`: scaling time by a positive factor preserves the time-first
  orientation.
* `mem_interiorOpens_iff_of_atlas`, `isLocalDiffeomorph_interiorOpens_val`: `int K` is the
  interior of `K` in `M`, and `int K → M` is a local diffeomorphism.
* `exists_neckEnd_map`: `(y, s) ↦ c(y, endReparam ε s)` is a smooth open embedding
  `Y × ℝ → int K` and a local diffeomorphism; `neckEnd_orientation`: it carries the time-first
  orientation to the interior orientation when `c` does so on the inner half of the neck.
* `exists_cylindricalEnd_interior`: `int K` carries a metric with a cylindrical end
  (`CylindricalEnd`, for the interior orientation of `C.orientation o`) along this map, equal to
  the ambient metric `g` off `E(Y × [-1, ∞))`.
-/

noncomputable section

open Set Function Filter Manifold DifferentialGeometry
open scoped Manifold ContDiff Topology

namespace IndexTheory

section EndReparam

/-- The reparametrization `s ↦ -ε / (1 + eˢ)`, a diffeomorphism `ℝ ≃ (-ε, 0)`. -/
def endReparam (ε s : ℝ) : ℝ := -ε / (1 + Real.exp s)

theorem one_add_exp_pos (s : ℝ) : 0 < 1 + Real.exp s := by positivity

theorem endReparam_mem {ε : ℝ} (hε : 0 < ε) (s : ℝ) : endReparam ε s ∈ Ioo (-ε) 0 := by
  have h1 := one_add_exp_pos s
  have h2 : 1 < 1 + Real.exp s := by linarith [Real.exp_pos s]
  constructor
  · rw [endReparam, lt_div_iff₀ h1]
    nlinarith
  · exact div_neg_of_neg_of_pos (by linarith) h1

theorem endReparam_strictMono {ε : ℝ} (hε : 0 < ε) : StrictMono (endReparam ε) := by
  intro a b hab
  have ha := one_add_exp_pos a
  have hb := one_add_exp_pos b
  have he : Real.exp a < Real.exp b := Real.exp_lt_exp.mpr hab
  rw [endReparam, endReparam, div_lt_div_iff₀ ha hb]
  nlinarith

theorem contDiff_endReparam (ε : ℝ) : ContDiff ℝ ∞ (endReparam ε) :=
  contDiff_const.div (contDiff_const.add Real.contDiff_exp) fun s => (one_add_exp_pos s).ne'

theorem hasDerivAt_endReparam (ε s : ℝ) :
    HasDerivAt (endReparam ε) (ε * Real.exp s / (1 + Real.exp s) ^ 2) s := by
  have h := (hasDerivAt_const s (-ε)).div ((hasDerivAt_const s (1 : ℝ)).add
    (Real.hasDerivAt_exp s)) (one_add_exp_pos s).ne'
  show HasDerivAt (fun t => -ε / (1 + Real.exp t)) _ s
  convert h using 1
  simp only [Pi.add_apply]
  ring

theorem deriv_endReparam_pos {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    0 < ε * Real.exp s / (1 + Real.exp s) ^ 2 := by
  have := one_add_exp_pos s
  positivity

theorem endReparam_surjOn {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : t ∈ Ioo (-ε) 0) :
    ∃ s, endReparam ε s = t := by
  have ht0 : t < 0 := ht.2
  have hq : 0 < -ε / t - 1 := by
    have : 1 < -ε / t := by
      rw [lt_div_iff_of_neg ht0]
      linarith [ht.1]
    linarith
  refine ⟨Real.log (-ε / t - 1), ?_⟩
  rw [endReparam, Real.exp_log hq]
  have : (1 : ℝ) + (-ε / t - 1) = -ε / t := by ring
  rw [this]
  field_simp

end EndReparam

section OrientationMap

variable {M N P : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
  [AddCommGroup P] [Module ℝ P] {ι : Type*}

theorem orientation_map_trans (e : M ≃ₗ[ℝ] N) (f : N ≃ₗ[ℝ] P) (x : Orientation ℝ M ι) :
    Orientation.map ι (e.trans f) x = Orientation.map ι f (Orientation.map ι e x) := by
  induction x using Module.Ray.ind with
  | h v hv =>
    rw [Orientation.map_apply, Orientation.map_apply, Orientation.map_apply]
    rfl

end OrientationMap

section TimeFirstScale

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

/-- Scaling the time direction by a positive factor preserves the time-first orientation. -/
theorem timeFirstOrientation_map_timeScale (h : SmoothRiemannianMetric (𝓡 3) Y)
    (oY : ManifoldOrientation (𝓡 3) Y 3) (p : Y × ℝ) (t : ℝ) {d : ℝ} (hd : 0 < d)
    (L : (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ₗ[ℝ] (EuclideanSpace ℝ (Fin 3) × ℝ))
    (hL : ∀ v, L v = (v.1, d * v.2)) :
    Orientation.map (Fin 4) L ((timeFirstOrientation h oY).orientation p) =
      (timeFirstOrientation h oY).orientation (p.1, t) := by
  have hLs : ∀ v, L.symm v = (v.1, d⁻¹ * v.2) := by
    intro v
    rw [LinearEquiv.symm_apply_eq, hL]
    refine Prod.ext rfl ?_
    show v.2 = d * (d⁻¹ * v.2)
    rw [← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul]
  unfold timeFirstOrientation
  rw [DifferentialForm.orientation_orientation, DifferentialForm.orientation_orientation]
  refine Eq.trans (Orientation.map_apply (ι := Fin 4) L _ _) ((ray_eq_iff _ _).mpr ?_)
  have heq : ((timeFirstForm (metricVolumeForm h oY) p).toAlternatingMap).compLinearMap
      L.symm.toLinearMap =
      d⁻¹ • (timeFirstForm (metricVolumeForm h oY) (p.1, t)).toAlternatingMap := by
    apply AlternatingMap.ext
    intro v
    change timeFirstForm (metricVolumeForm h oY) p (fun i => L.symm (v i)) =
      d⁻¹ * timeFirstForm (metricVolumeForm h oY) (p.1, t) v
    refine (timeFirstForm_apply (metricVolumeForm h oY) p (fun i => L.symm (v i))).trans
      (Eq.trans ?_ (congrArg (fun r => d⁻¹ * r)
        (timeFirstForm_apply (metricVolumeForm h oY) (p.1, t) v)).symm)
    simp only [hLs]
    ring
  have hs := SameRay.sameRay_pos_smul_left (R := ℝ)
    ((timeFirstForm (metricVolumeForm h oY) (p.1, t)).toAlternatingMap) (inv_pos.mpr hd)
  rw [← heq] at hs
  exact hs

end TimeFirstScale

section ReparamMap

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

omit [IsManifold (𝓡 3) ∞ Y] in
theorem contMDiff_endReparamMap (ε : ℝ) :
    ContMDiff ((𝓡 3).prod 𝓘(ℝ, ℝ)) ((𝓡 3).prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map (id : Y → Y) (endReparam ε)) :=
  contMDiff_id.prodMap (contDiff_endReparam ε).contMDiff

omit [IsManifold (𝓡 3) ∞ Y] in
theorem mfderiv_endReparamMap (ε : ℝ) (p : Y × ℝ) (v : EuclideanSpace ℝ (Fin 3) × ℝ) :
    mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Prod.map (id : Y → Y) (endReparam ε))
      p v = (v.1, (ε * Real.exp p.2 / (1 + Real.exp p.2) ^ 2) * v.2) := by
  rw [mfderiv_prodMap mdifferentiableAt_id
    ((contDiff_endReparam ε).contMDiff.mdifferentiableAt (by simp)), mfderiv_id,
    mfderiv_eq_fderiv, (hasDerivAt_endReparam ε p.2).hasFDerivAt.fderiv]
  exact Prod.ext rfl (mul_comm _ _)

/-- The time-scaling equivalence `(v, a) ↦ (v, d a)`. -/
def timeScaleEquiv (d : ℝ) (hd : d ≠ 0) :
    (EuclideanSpace ℝ (Fin 3) × ℝ) ≃L[ℝ] (EuclideanSpace ℝ (Fin 3) × ℝ) :=
  (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3))).prodCongr
    (LinearEquiv.smulOfNeZero ℝ ℝ d hd).toContinuousLinearEquiv

theorem timeScaleEquiv_apply (d : ℝ) (hd : d ≠ 0) (v : EuclideanSpace ℝ (Fin 3) × ℝ) :
    timeScaleEquiv d hd v = (v.1, d * v.2) := rfl

theorem isLocalDiffeomorph_endReparamMap {ε : ℝ} (hε : 0 < ε) :
    IsLocalDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) ((𝓡 3).prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map (id : Y → Y) (endReparam ε)) := by
  intro p
  refine DifferentialGeometry.Topology.isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible_mfderiv
    isOpen_univ (mem_univ p) (contMDiff_endReparamMap ε).contMDiffOn
    ⟨timeScaleEquiv _ (deriv_endReparam_pos hε p.2).ne', ?_⟩
  ext1 v
  exact (mfderiv_endReparamMap ε p v).symm

end ReparamMap

end IndexTheory

namespace IndexTheory

open IndexTheory.Topology
open DifferentialGeometry.Topology (SmoothBoundaryAtlas)

section LocalDiffeoLeft

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {HE HF HG : Type*} [TopologicalSpace HE] [TopologicalSpace HF] [TopologicalSpace HG]
  {I : ModelWithCorners ℝ E HE} {J : ModelWithCorners ℝ F HF} {L : ModelWithCorners ℝ G HG}
  {X P Q : Type*} [TopologicalSpace X] [ChartedSpace HE X] [TopologicalSpace P]
  [ChartedSpace HF P] [TopologicalSpace Q] [ChartedSpace HG Q]

/-- If `ι ∘ f` and `ι` are local diffeomorphisms (at the relevant points) and `f` is continuous,
then `f` is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_of_comp_left {f : X → P} {ι : P → Q} {x : X}
    (hι : IsLocalDiffeomorphAt J L ∞ ι (f x)) (hf : IsLocalDiffeomorphAt I L ∞ (ι ∘ f) x)
    (hc : ContinuousAt f x) : IsLocalDiffeomorphAt I J ∞ f x := by
  have hcomp := hf.comp (K := J) (P := P) hι.localInverse_isLocalDiffeomorphAt
  apply DifferentialGeometry.IsLocalDiffeomorphAt.of_eventuallyEq _ hcomp
  exact (hι.localInverse_eventuallyEq_left.comp_tendsto hc).symm

end LocalDiffeoLeft

section NeckInterior

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  {K : Set M}

/-- Membership in the interior of the domain. -/
theorem mem_interiorOpens_iff_of_atlas (C : SmoothBoundaryAtlas (𝓡 4) 4 K)
    (hzero : ∀ x : K, C.ambientChart x x.val 0 = 0 ↔ x.val ∈ frontier K) (x : K) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    x ∈ interiorOpens (n := 3) (M := K) ↔ x.val ∈ interior K := by
  intro _ _
  have hb : (𝓡∂ 4).IsBoundaryPoint x ↔ x.val ∈ frontier K :=
    C.isBoundaryPoint_iff_mem_frontier hzero x
  change ¬ (𝓡∂ 4).IsBoundaryPoint x ↔ _
  rw [hb, ← mem_interior_iff_notMem_frontier]
  exact x.property

/-- The inclusion `int K → M` is a local diffeomorphism. -/
theorem isLocalDiffeomorph_interiorOpens_val (C : SmoothBoundaryAtlas (𝓡 4) 4 K)
    (hzero : ∀ x : K, C.ambientChart x x.val 0 = 0 ↔ x.val ∈ frontier K) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let _ := interiorOpensChartedSpace (n := 3) (M := K)
    IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡 4) ∞
      (fun x : interiorOpens (n := 3) (M := K) => x.val.val) := by
  intro _ _ _
  have h1 : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡∂ 4) ∞
      (fun x : interiorOpens (n := 3) (M := K) => x.val) :=
    DifferentialGeometry.isLocalDiffeomorph_comp
      (DifferentialGeometry.isLocalDiffeomorph_subtype_val (interiorOpens (n := 3) (M := K)))
      (DifferentialGeometry.Manifold.interiorAtlasDiffeomorph (𝓡∂ 4) ∞
        (M := interiorOpens (n := 3) (M := K))).symm.isLocalDiffeomorph
  intro x
  exact (h1 x).comp (K := 𝓡 4) (P := M) (C.isLocalDiffeomorphAt_subtype_val
    ((mem_interiorOpens_iff_of_atlas C hzero x.val).mp x.property))

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

/-- **The end map of a product neck.** Reparametrizing the inner half `Y × (-ε, 0)` of a neck
by `endReparam ε` gives a smooth open embedding `Y × ℝ → int K` which is a local
diffeomorphism. -/
theorem exists_neckEnd_map (C : SmoothBoundaryAtlas (𝓡 4) 4 K)
    (hzero : ∀ x : K, C.ambientChart x x.val 0 = 0 ↔ x.val ∈ frontier K)
    (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) (Y × ℝ) M ∞) {ε : ℝ} (hε : 0 < ε)
    (hsrc : univ ×ˢ Ioo (-ε) ε ⊆ c.source)
    (hin : ∀ z t, t ∈ Ioo (-ε) 0 → c (z, t) ∈ interior K) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let _ := interiorOpensChartedSpace (n := 3) (M := K)
    ∃ e : Y × ℝ → interiorOpens (n := 3) (M := K),
      (∀ p, (e p).val.val = c (p.1, endReparam ε p.2)) ∧ Topology.IsOpenEmbedding e ∧
        ∀ p, IsLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ e p := by
  intro _ _ _
  have hmem : ∀ p : Y × ℝ, (p.1, endReparam ε p.2) ∈ c.source := fun p =>
    hsrc ⟨mem_univ _, (endReparam_mem hε p.2).1, (endReparam_mem hε p.2).2.trans hε⟩
  have hinK : ∀ p : Y × ℝ, c (p.1, endReparam ε p.2) ∈ interior K := fun p =>
    hin p.1 _ (endReparam_mem hε p.2)
  let e : Y × ℝ → interiorOpens (n := 3) (M := K) := fun p =>
    ⟨⟨c (p.1, endReparam ε p.2), interior_subset (hinK p)⟩,
      (mem_interiorOpens_iff_of_atlas C hzero _).mpr (hinK p)⟩
  have hι := isLocalDiffeomorph_interiorOpens_val C hzero
  have hf₀ : ∀ p : Y × ℝ, IsLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) ∞
      (c ∘ Prod.map (id : Y → Y) (endReparam ε)) p := fun p =>
    (isLocalDiffeomorph_endReparamMap hε p).comp (K := 𝓡 4) (P := M)
      (c.isLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) ∞ (hmem p))
  have hind : Topology.IsInducing (fun x : interiorOpens (n := 3) (M := K) => x.val.val) :=
    Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal
  have hcont : Continuous e := by
    rw [hind.continuous_iff]
    exact continuous_iff_continuousAt.mpr fun p =>
      (IsLocalDiffeomorphAt.contMDiffAt (hf₀ p)).continuousAt
  have hloc : ∀ p, IsLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      e p := fun p =>
    isLocalDiffeomorphAt_of_comp_left (hι (e p)) (hf₀ p) hcont.continuousAt
  have hinj : Function.Injective e := by
    intro p q hpq
    have h1 : c (p.1, endReparam ε p.2) = c (q.1, endReparam ε q.2) :=
      congrArg (fun x : interiorOpens (n := 3) (M := K) => x.val.val) hpq
    have h2 := c.toOpenPartialHomeomorph.injOn (hmem p) (hmem q) h1
    have h3 : endReparam ε p.2 = endReparam ε q.2 := congrArg Prod.snd h2
    have h4 : p.1 = q.1 := by
      have := congrArg Prod.fst h2
      exact this
    exact Prod.ext h4 ((endReparam_strictMono hε).injective h3)
  refine ⟨e, fun p => rfl, ?_, hloc⟩
  exact Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hcont hinj
    (IsLocalDiffeomorph.isOpenMap (fun p => hloc p))

/-- **Orientation of the end map.** If the neck carries the time-first orientation to `o` on its
inner half, then the end map carries it to the interior orientation of `int K`. -/
theorem neckEnd_orientation [IsManifold (𝓡 4) ∞ M] (C : SmoothBoundaryAtlas (𝓡 4) 4 K)
    (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) (Y × ℝ) M ∞) {ε : ℝ} (hε : 0 < ε)
    (hsrc : univ ×ˢ Ioo (-ε) ε ⊆ c.source)
    (o : ManifoldOrientation (𝓡 4) M 4) (h : SmoothRiemannianMetric (𝓡 3) Y)
    (oY : ManifoldOrientation (𝓡 3) Y 3)
    (hor : ∀ z t (ht : t ∈ Ioo (-ε) 0), Orientation.map (Fin 4)
      ((c.isLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) ∞
        (hsrc ⟨mem_univ z, ht.1, ht.2.trans hε⟩)).mfderivToContinuousLinearEquiv
          (by simp)).toLinearEquiv
        ((timeFirstOrientation h oY).orientation (z, t)) = o.orientation (c (z, t))) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let _ := interiorOpensChartedSpace (n := 3) (M := K)
    let _ : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ (interiorOpens (n := 3) (M := K)) :=
      DifferentialGeometry.Manifold.interiorIsManifold (𝓡∂ 4) ∞
    ∀ (e : Y × ℝ → interiorOpens (n := 3) (M := K))
      (_he : ∀ p, (e p).val.val = c (p.1, endReparam ε p.2))
      (hloc : ∀ p, IsLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
        e p) (p : Y × ℝ),
      Orientation.map (Fin 4) ((hloc p).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
        ((timeFirstOrientation h oY).orientation p) =
      (interiorOrientation (C.orientation o)).orientation (e p) := by
  intro _ _ _ _ e he hloc p
  have hmem : (p.1, endReparam ε p.2) ∈ c.source :=
    hsrc ⟨mem_univ _, (endReparam_mem hε p.2).1, (endReparam_mem hε p.2).2.trans hε⟩
  have hd := deriv_endReparam_pos hε p.2
  -- the chain rule for `ι ∘ e = c ∘ φ`
  have hfun : (fun y : interiorOpens (n := 3) (M := K) => y.val.val) ∘ e =
      c ∘ Prod.map (id : Y → Y) (endReparam ε) := funext fun p' => he p'
  have hval := hasMFDerivAt_val_interiorOpens (n := 3) (K := K) (e p)
  have hvalK : MDifferentiableAt (𝓡∂ 4) (𝓡 4) (Subtype.val : K → M) (e p).val :=
    (C.contMDiff_subtype_val (e p).val).mdifferentiableAt (by simp)
  have hιd : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡 4)
      (fun y : interiorOpens (n := 3) (M := K) => y.val.val) (e p) =
      mfderiv (𝓡∂ 4) (𝓡 4) (Subtype.val : K → M) (e p).val := by
    have h1 := mfderiv_comp (e p) hvalK hval.mdifferentiableAt
    rw [hval.mfderiv] at h1
    exact h1
  have hιmd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡 4)
      (fun y : interiorOpens (n := 3) (M := K) => y.val.val) (e p) :=
    hvalK.comp (e p) hval.mdifferentiableAt
  have hemd : MDifferentiableAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) e p :=
    (hloc p).contMDiffAt.mdifferentiableAt (by simp)
  have hcmd : MDifferentiableAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) c (p.1, endReparam ε p.2) :=
    (c.contMDiffOn_toFun.contMDiffAt (c.open_source.mem_nhds hmem)).mdifferentiableAt (by simp)
  have hφmd : MDifferentiableAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) ((𝓡 3).prod 𝓘(ℝ, ℝ))
      (Prod.map (id : Y → Y) (endReparam ε)) p :=
    (contMDiff_endReparamMap ε p).mdifferentiableAt (by simp)
  have hchain : ∀ v, C.inclusionDifferentialEquiv (e p).val
      (mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) e p v) =
      mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) c (p.1, endReparam ε p.2)
        (timeScaleEquiv _ hd.ne' v) := by
    intro v
    have h1 := mfderiv_comp p hιmd hemd
    have h2 := mfderiv_comp p hcmd hφmd
    rw [hfun, h2, hιd] at h1
    have h3 := congrArg (fun L => L v) h1
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply] at h3
    exact h3.symm.trans (congrArg _ (mfderiv_endReparamMap ε p v))
  -- orientations
  let Lc := (c.isLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) ∞ hmem).mfderivToContinuousLinearEquiv
      (by simp)
  let dcL := ((hloc p).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
  let inclL := (C.inclusionDifferentialEquiv (e p).val).toLinearEquiv
  have htrans : dcL.trans inclL = (timeScaleEquiv _ hd.ne').toLinearEquiv.trans Lc.toLinearEquiv :=
    LinearEquiv.ext fun v => hchain v
  have hO := C.orientation_map_inclusion o (e p).val
  apply (Orientation.map (Fin 4) inclL).injective
  have s1 : Orientation.map (Fin 4) inclL
      (Orientation.map (Fin 4) dcL ((timeFirstOrientation h oY).orientation p)) =
      Orientation.map (Fin 4) (dcL.trans inclL) ((timeFirstOrientation h oY).orientation p) :=
    (orientation_map_trans _ _ _).symm
  have s2 := congrArg (fun L => Orientation.map (Fin 4) L
    ((timeFirstOrientation h oY).orientation p)) htrans
  have s3 : Orientation.map (Fin 4)
      ((timeScaleEquiv _ hd.ne').toLinearEquiv.trans Lc.toLinearEquiv)
      ((timeFirstOrientation h oY).orientation p) =
      Orientation.map (Fin 4) Lc.toLinearEquiv (Orientation.map (Fin 4)
        (timeScaleEquiv _ hd.ne').toLinearEquiv ((timeFirstOrientation h oY).orientation p)) :=
    orientation_map_trans _ _ _
  have s4 := congrArg (Orientation.map (Fin 4) Lc.toLinearEquiv)
    (timeFirstOrientation_map_timeScale h oY p (endReparam ε p.2) hd
      (timeScaleEquiv _ hd.ne').toLinearEquiv fun _ => rfl)
  have s5 := hor p.1 (endReparam ε p.2) (endReparam_mem hε p.2)
  have s6 : o.orientation (c (p.1, endReparam ε p.2)) =
      Orientation.map (Fin 4) inclL ((interiorOrientation (C.orientation o)).orientation (e p)) := by
    rw [← he p]
    exact hO.symm
  exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans s6))))

end NeckInterior

end IndexTheory

namespace IndexTheory

open IndexTheory.Topology
open DifferentialGeometry.Topology (SmoothBoundaryAtlas)

section InteriorEnd

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] {K : Set M}
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]

/-- **E0b for a product-neck domain.** Let `K ⊆ M` (`M` compact) be a domain bounded by a
product neck `c : Y × (-ε, ε) → M` (as in `productNeckDomain_structure`), with a smooth boundary
atlas `C` whose boundary points are `c(Y × {0})`, and suppose `c` carries the time-first
orientation of `Y × ℝ` to `o` on the inner half `Y × (-ε, 0)`. Then the interior `int K` carries a
metric `ĝ` and a cylindrical end `E` (for the interior orientation and `(Y, h, o_Y)`), with
`E(y, s) = c(y, endReparam ε s)`, and `ĝ = g` (on `int K ⊆ M`) off `E(Y × [-1, ∞))`. -/
theorem exists_cylindricalEnd_interior [CompactSpace M]
    (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) (Y × ℝ) M ∞) {ε : ℝ} (hε : 0 < ε)
    (hsrc : univ ×ˢ Ioo (-ε) ε ⊆ c.source) (hK : IsClosed K)
    (hside : ∀ z t, t ∈ Ioo (-ε) ε → (c (z, t) ∈ K ↔ t ≤ 0))
    (hfr : frontier K ⊆ c '' (univ ×ˢ Ioo (-ε) ε))
    (C : SmoothBoundaryAtlas (𝓡 4) 4 K)
    (hC : ∀ x : K, C.ambientChart x x.val 0 = 0 ↔ x.val ∈ range (fun z : Y => c (z, 0)))
    (g : SmoothRiemannianMetric (𝓡 4) M) (o : ManifoldOrientation (𝓡 4) M 4)
    (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
    (hor : ∀ z t (ht : t ∈ Ioo (-ε) 0), Orientation.map (Fin 4)
      ((c.isLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) ∞
        (hsrc ⟨mem_univ z, ht.1, ht.2.trans hε⟩)).mfderivToContinuousLinearEquiv
          (by simp)).toLinearEquiv
        ((timeFirstOrientation h oY).orientation (z, t)) = o.orientation (c (z, t))) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let _ := interiorOpensChartedSpace (n := 3) (M := K)
    let _ : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ (interiorOpens (n := 3) (M := K)) :=
      DifferentialGeometry.Manifold.interiorIsManifold (𝓡∂ 4) ∞
    ∃ ĝ : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (interiorOpens (n := 3) (M := K)),
      ∃ E : CylindricalEnd (interiorOpens (n := 3) (M := K)) Y ĝ
          (interiorOrientation (C.orientation o)) h oY,
        (∀ p, (E.toFun p).val.val = c (p.1, endReparam ε p.2)) ∧
        ∀ x, x ∉ E.toFun '' {p | -1 ≤ p.2} → ∀ v w, ĝ.inner x v w =
          g.inner x.val.val
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡 4)
              (fun y : interiorOpens (n := 3) (M := K) => y.val.val) x v)
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡 4)
              (fun y : interiorOpens (n := 3) (M := K) => y.val.val) x w) := by
  intro _ _ _ _
  have hfront := frontier_productNeckDomain c hε hsrc hK hside hfr
  have hzero : ∀ x : K, C.ambientChart x x.val 0 = 0 ↔ x.val ∈ frontier K := fun x => by
    rw [hfront]
    exact hC x
  -- the inner half of the neck lies in the interior
  have hin : ∀ z t, t ∈ Ioo (-ε) 0 → c (z, t) ∈ interior K := by
    intro z t ht
    have hV : IsOpen (c '' (univ ×ˢ Ioo (-ε) 0)) :=
      c.toOpenPartialHomeomorph.isOpen_image_of_subset_source (isOpen_univ.prod isOpen_Ioo)
        (fun w hw => hsrc ⟨mem_univ _, hw.2.1, lt_trans hw.2.2 hε⟩)
    have hVK : c '' (univ ×ˢ Ioo (-ε) 0) ⊆ K := by
      rintro _ ⟨w, hw, rfl⟩
      exact (hside w.1 w.2 ⟨hw.2.1, lt_trans hw.2.2 hε⟩).mpr hw.2.2.le
    exact interior_maximal hVK hV ⟨(z, t), ⟨mem_univ _, ht⟩, rfl⟩
  have hnotfr : ∀ z, c (z, 0) ∉ interior K := by
    intro z hz
    have h1 : c (z, 0) ∈ frontier K := by
      rw [hfront]
      exact ⟨z, rfl⟩
    exact h1.2 hz
  obtain ⟨e, he, hemb, hloc⟩ := exists_neckEnd_map C hzero c hε hsrc hin
  have hι := isLocalDiffeomorph_interiorOpens_val C hzero
  let ι : interiorOpens (n := 3) (M := K) → M := fun y => y.val.val
  have hιinj : Function.Injective ι := fun a b hab =>
    Subtype.val_injective (Subtype.val_injective hab)
  have hιemb : Topology.IsEmbedding ι :=
    Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal
  have hint : ∀ x : interiorOpens (n := 3) (M := K), ι x ∈ interior K := fun x =>
    (mem_interiorOpens_iff_of_atlas C hzero x.val).mp x.property
  have hcmem : ∀ z t, t ∈ Ioo (-ε) ε → (z, t) ∈ c.source := fun z t ht => hsrc ⟨mem_univ z, ht⟩
  -- from a point of the neck in the interior back to the end map
  have hback : ∀ (x : interiorOpens (n := 3) (M := K)) z t, t ∈ Ioo (-ε) ε → ι x = c (z, t) →
      t < 0 ∧ ∃ s, endReparam ε s = t ∧ e (z, s) = x := by
    intro x z t ht hx
    have htle : t ≤ 0 := (hside z t ht).mp (hx ▸ interior_subset (hint x))
    have htne : t ≠ 0 := by
      rintro rfl
      exact hnotfr z (hx ▸ hint x)
    have htlt : t < 0 := lt_of_le_of_ne htle htne
    obtain ⟨s, hs⟩ := endReparam_surjOn hε ⟨ht.1, htlt⟩
    refine ⟨htlt, s, hs, hιinj ?_⟩
    show (e (z, s)).val.val = ι x
    rw [he, hx]
    exact congrArg (fun r => c (z, r)) hs
  -- closed far parts
  have hcl : ∀ T : ℝ, IsClosed (e '' {p | T ≤ p.2}) := by
    intro T
    have hS : IsCompact (c '' (univ ×ˢ Icc (endReparam ε T) 0)) := by
      refine (isCompact_univ.prod isCompact_Icc).image_of_continuousOn
        (c.contMDiffOn_toFun.continuousOn.mono ?_)
      rintro ⟨z, t⟩ ⟨-, ht⟩
      exact hcmem z t ⟨lt_of_lt_of_le (endReparam_mem hε T).1 ht.1, lt_of_le_of_lt ht.2 hε⟩
    have heq : e '' {p | T ≤ p.2} = ι ⁻¹' (c '' (univ ×ˢ Icc (endReparam ε T) 0)) := by
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        refine ⟨(p.1, endReparam ε p.2), ⟨mem_univ _,
          (endReparam_strictMono hε).monotone hp, (endReparam_mem hε p.2).2.le⟩, (he p).symm⟩
      · rintro ⟨⟨z, t⟩, ⟨-, ht⟩, hx⟩
        obtain ⟨-, s, hs, hes⟩ := hback x z t
          ⟨lt_of_lt_of_le (endReparam_mem hε T).1 ht.1, lt_of_le_of_lt ht.2 hε⟩ hx.symm
        refine ⟨(z, s), ?_, hes⟩
        show T ≤ s
        rw [← (endReparam_strictMono hε).le_iff_le, hs]
        exact ht.1
    rw [heq]
    exact hS.isClosed.preimage hιemb.continuous
  -- compact complement of the end
  have hcpt : IsCompact (e '' {p | 0 < p.2})ᶜ := by
    rw [hιemb.isCompact_iff]
    have hO : IsOpen (c '' (univ ×ˢ Ioo (endReparam ε 0) ε)) :=
      c.toOpenPartialHomeomorph.isOpen_image_of_subset_source (isOpen_univ.prod isOpen_Ioo)
        (fun w hw => hcmem w.1 w.2 ⟨lt_trans (endReparam_mem hε 0).1 hw.2.1, hw.2.2⟩)
    have hB : IsCompact (K ∩ (c '' (univ ×ˢ Ioo (endReparam ε 0) ε))ᶜ) :=
      hK.isCompact.inter_right hO.isClosed_compl
    have hset : ι '' (e '' {p | 0 < p.2})ᶜ =
        K ∩ (c '' (univ ×ˢ Ioo (endReparam ε 0) ε))ᶜ := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨interior_subset (hint x), ?_⟩
        rintro ⟨⟨y, t⟩, ⟨-, ht⟩, hyt⟩
        obtain ⟨-, s, hs, hes⟩ := hback x y t
          ⟨lt_trans (endReparam_mem hε 0).1 ht.1, ht.2⟩ hyt.symm
        apply hx
        refine ⟨(y, s), ?_, hes⟩
        show 0 < s
        rw [← (endReparam_strictMono hε).lt_iff_lt, hs]
        exact ht.1
      · rintro ⟨hzK, hzc⟩
        have hzi : z ∈ interior K := by
          refine (mem_interior_iff_notMem_frontier hzK).mpr fun hzf => ?_
          rw [hfront] at hzf
          obtain ⟨y, rfl⟩ := hzf
          exact hzc ⟨(y, 0), ⟨mem_univ _, (endReparam_mem hε 0).2, hε⟩, rfl⟩
        refine ⟨⟨⟨z, hzK⟩, (mem_interiorOpens_iff_of_atlas C hzero ⟨z, hzK⟩).mpr hzi⟩, ?_, rfl⟩
        rintro ⟨p, hp, hpe⟩
        apply hzc
        refine ⟨(p.1, endReparam ε p.2), ⟨mem_univ _, (endReparam_strictMono hε) hp,
          lt_trans (endReparam_mem hε p.2).2 hε⟩, ?_⟩
        have h1 := congrArg ι hpe
        rw [← he p]
        exact h1
    rw [hset]
    exact hB
  have hcont : ContMDiff ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ e := fun p =>
    (hloc p).contMDiffAt
  obtain ⟨ĝ, E, hE, hagree⟩ := exists_cylindricalEnd_metric
    (DifferentialGeometry.Geometry.Metric.pullbackMetricOfInjectiveLocalDiffeomorph g ι hι hιinj)
    (interiorOrientation (C.orientation o)) h oY e hcont hemb
    (fun p => (hloc p).mfderivToContinuousLinearEquiv (by simp)) (fun p v => rfl)
    (fun p _ => neckEnd_orientation C c hε hsrc o h oY hor e he hloc p) hcpt hcl
  refine ⟨ĝ, E, fun p => by rw [hE]; exact he p, fun x hx v w => ?_⟩
  rw [hE] at hx
  rw [hagree x hx]
  exact DifferentialGeometry.Geometry.Metric.pullbackMetricOfInjectiveLocalDiffeomorph_inner g ι hι hιinj x v w

end InteriorEnd

end IndexTheory
