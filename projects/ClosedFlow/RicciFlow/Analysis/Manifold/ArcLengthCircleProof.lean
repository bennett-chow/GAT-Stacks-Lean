/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Manifold.ArcLengthCircle
import DifferentialGeometry.Topology.Flow.Circle
import DifferentialGeometry.Topology.Manifold.OneManifold.CircleClassification
import DifferentialGeometry.Geometry.Measure.LocalIsometry
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Euclidean
import DifferentialGeometry.Geometry.Metric.Evaluation
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Open

/-! # Proof of `ArcLengthCircleStatement`

Route. The component `C` of `x` is open and closed, hence a compact connected boundaryless
one-manifold. It carries a nowhere vanishing smooth vector field
(`exists_nonvanishing_vectorField_of_finrank_eq_one`); normalizing it by the restricted metric
gives a smooth unit field `u`. The integral curve of `u` through `x` is a periodic local
diffeomorphism onto `C` (as in `exists_addCircle_diffeomorph_of_isLocalDiffeomorph_orbits`), of
unit speed. Its minimal period is `ℓ`. The volume identity follows from the volume invariance of
injective local isometries (`riemannianVolumeMeasure_map_of_injective_local_isometry`) applied to
the open interval `(0, ℓ)` with its Euclidean metric, together with the null point `γ 0`.
-/

set_option autoImplicit false

noncomputable section

open Set MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

namespace RicciFlow.Analysis.Manifold

/-! ### Periodic functions: injectivity on every fundamental interval -/

theorem arcLengthCircle_injOn_Ico_add {N : Type*} {γ : ℝ → N} {T : ℝ} (hT : 0 < T)
    (hper : Function.Periodic γ T) (hinj : InjOn γ (Ico 0 T)) (a : ℝ) :
    InjOn γ (Ico a (a + T)) := by
  intro s hs t ht hst
  have hred : ∀ r : ℝ, γ (toIcoMod hT 0 r) = γ r := fun r => by
    rw [← self_sub_toIcoDiv_zsmul]
    exact hper.sub_zsmul_eq _
  have hmem : ∀ r : ℝ, toIcoMod hT 0 r ∈ Ico 0 T := fun r => by
    simpa using toIcoMod_mem_Ico hT 0 r
  have hmod : toIcoMod hT 0 s = toIcoMod hT 0 t :=
    hinj (hmem s) (hmem t) (by rw [hred, hred, hst])
  obtain ⟨n, hn⟩ := (toIcoMod_eq_toIcoMod hT).1 hmod
  have h2 : toIcoMod hT a s = toIcoMod hT a t := (toIcoMod_eq_toIcoMod hT).2 ⟨n, hn⟩
  rwa [(toIcoMod_eq_self hT).2 hs, (toIcoMod_eq_self hT).2 ht] at h2

theorem arcLengthCircle_range_eq_image_Ico {N : Type*} {γ : ℝ → N} {T : ℝ} (hT : 0 < T)
    (hper : Function.Periodic γ T) : range γ = γ '' Ico 0 T := by
  refine Subset.antisymm ?_ (image_subset_range _ _)
  rintro y ⟨s, rfl⟩
  refine ⟨toIcoMod hT 0 s, by simpa using toIcoMod_mem_Ico hT 0 s, ?_⟩
  rw [← self_sub_toIcoDiv_zsmul]
  exact hper.sub_zsmul_eq _

/-! ### Child 1: the periodic orbit of a nowhere vanishing field -/

section Orbit

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- **Child 1.** On a compact connected boundaryless one-manifold, the integral curve of a
smooth nowhere vanishing vector field is a periodic local diffeomorphism onto the manifold,
injective on a minimal period, with velocity the field. -/
theorem arcLengthCircle_exists_periodic_orbit (hdim : Module.finrank ℝ E = 1)
    (u : (x : M) → TangentSpace 𝓘(ℝ, E) x)
    (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun x => (⟨x, u x⟩ : TangentBundle 𝓘(ℝ, E) M)))
    (hne : ∀ x, u x ≠ 0) (x : M) :
    ∃ T : ℝ, 0 < T ∧ ∃ γ : ℝ → M, γ 0 = x ∧ Function.Periodic γ T ∧ InjOn γ (Ico 0 T) ∧
      Function.Surjective γ ∧ IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ ∧
      ∀ t, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t 1 = u (γ t) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hc := DifferentialGeometry.Analysis.ODE.exists_globalIntegralCurve_of_compactSupport
    u hu (isClosed_tsupport u).isCompact
  have hsmooth := DifferentialGeometry.Analysis.ODE.contMDiff_curveAt u hu hc
  let φ : _root_.Flow ℝ M :=
    { toFun := fun t y => DifferentialGeometry.Analysis.ODE.curveAt u hc y t
      cont' := hsmooth.continuous
      map_zero' := DifferentialGeometry.Analysis.ODE.curveAt_zero u hc
      map_add' := fun s t y => by
        simpa only [add_comm] using DifferentialGeometry.Analysis.ODE.curveAt_add
          u (hu.of_le (by norm_num)) hc y t s }
  have hderiv : ∀ (y : M) (t : ℝ), mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s : ℝ => φ s y) t =
      (1 : ℝ →L[ℝ] ℝ).smulRight (u (φ t y)) := fun y t =>
    (DifferentialGeometry.Analysis.ODE.curveAt_integralCurve u hc y t).mfderiv
  have hφ : ∀ y, IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun t : ℝ => φ t y) := by
    intro y
    apply DifferentialGeometry.Topology.Manifold.isLocalDiffeomorph_of_injective_mfderiv
      (fun t : ℝ => φ t y) (hsmooth.comp (contMDiff_id.prodMk contMDiff_const))
    · intro t
      rw [hderiv y t]
      change Function.Injective (fun a : ℝ => a • u (φ t y))
      exact smul_left_injective ℝ (hne (φ t y))
    · simpa using hdim.symm
  have hopen := fun y => (hφ y).isOpenMap
  have hnon : ∃ s : ℝ, φ s x ≠ x := by
    by_contra h
    push Not at h
    have heq : (fun t : ℝ => φ t x) = fun _ => x := funext h
    have h0 := hderiv x 0
    rw [heq, mfderiv_const] at h0
    apply hne (φ 0 x)
    have h1 := congrArg (fun L : ℝ →L[ℝ] TangentSpace 𝓘(ℝ, E) x => L 1) h0
    exact (one_smul ℝ (u (φ 0 x))).symm.trans h1.symm
  obtain ⟨T, hT, hperT, hinjT, -⟩ := DifferentialGeometry.Topology.Flow.exists_minimal_pos_period
    φ hnon (DifferentialGeometry.Topology.Flow.exists_pos_period_of_isOpenMap φ hopen x)
  refine ⟨T, hT, fun t => φ t x, φ.map_zero_apply x, hperT, hinjT, ?_, hφ x, ?_⟩
  · intro y
    have hy : y ∈ φ.orbit x := by
      rw [DifferentialGeometry.Topology.Flow.orbit_eq_univ_of_isOpenMap φ hopen x]
      trivial
    obtain ⟨t, ht⟩ := φ.mem_orbit_iff.mp hy
    exact ⟨t, ht⟩
  · intro t
    rw [hderiv x t]
    exact one_smul ℝ (u (φ t x))

/-- **Child 2.** A compact connected boundaryless Riemannian one-manifold carries a smooth unit
vector field. -/
theorem arcLengthCircle_exists_unit_vectorField (hdim : Module.finrank ℝ E = 1)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    ∃ u : (x : M) → TangentSpace 𝓘(ℝ, E) x,
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
        (fun x => (⟨x, u x⟩ : TangentBundle 𝓘(ℝ, E) M)) ∧
      ∀ x, g.inner x (u x) (u x) = 1 := by
  obtain ⟨v, hv, hne⟩ :=
    Topology.Manifold.OneManifold.exists_nonvanishing_vectorField_of_finrank_eq_one
      (M := M) hdim
  let V : ContMDiffSection 𝓘(ℝ, E) E ∞ (TangentSpace 𝓘(ℝ, E) : M → Type _) := ⟨v, hv⟩
  have hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun x => g.inner x (v x) (v x)) :=
    DifferentialGeometry.Geometry.Metric.contMDiff_metric_inner g V V
  have hpos : ∀ x, 0 < g.inner x (v x) (v x) := fun x => g.pos x (v x) (hne x)
  let c : M → ℝ := fun x => (Real.sqrt (g.inner x (v x) (v x)))⁻¹
  have hc : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ c := by
    intro x
    have h1 : ContDiffAt ℝ ∞ (fun r : ℝ => (Real.sqrt r)⁻¹) (g.inner x (v x) (v x)) :=
      (Real.contDiffAt_sqrt (hpos x).ne').inv (Real.sqrt_pos.2 (hpos x)).ne'
    exact h1.comp_contMDiffAt (f := fun y => g.inner y (v y) (v y)) (hf x)
  refine ⟨fun x => c x • v x, hc.smul_section hv, ?_⟩
  intro x
  simp only [map_smul, smul_apply, smul_eq_mul, c]
  have hsq := Real.mul_self_sqrt (hpos x).le
  rw [← mul_assoc, ← mul_inv, hsq, inv_mul_cancel₀ (hpos x).ne']

end Orbit

/-! ### Child 3: the volume of a unit-speed periodic curve -/

section Volume

variable {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N] [IsManifold (𝓡 1) ∞ N] [T2Space N]
  [SigmaCompactSpace N]

/-- **Child 3a.** A unit-speed local diffeomorphism, injective on an open interval, carries
Lebesgue measure on the interval to the Riemannian volume of the image. -/
theorem arcLengthCircle_map_restrict_Ioo (g : SmoothRiemannianMetric (𝓡 1) N) {γ : ℝ → N}
    (hγ : IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ γ)
    (hunit : ∀ θ : ℝ, g.inner (γ θ) (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) γ θ 1)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) γ θ 1) = 1)
    {a b : ℝ} (hinj : InjOn γ (Ioo a b)) :
    letI : MeasurableSpace N := borel N
    Measure.map γ (volume.restrict (Ioo a b)) =
      (riemannianVolumeMeasure (𝓡 1) N g).restrict (γ '' Ioo a b) := by
  let : MeasurableSpace N := borel N
  have : BorelSpace N := ⟨rfl⟩
  let U : TopologicalSpace.Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
  let : MeasurableSpace U := borel U
  have : BorelSpace U := ⟨rfl⟩
  have : LocallyCompactSpace U := isOpen_Ioo.locallyCompactSpace
  have : SigmaCompactSpace U := inferInstance
  let gU : SmoothRiemannianMetric 𝓘(ℝ, ℝ) U :=
    (DifferentialGeometry.euclideanMetric (E := ℝ)).restrictOpen U
  let f : U → N := γ ∘ Subtype.val
  have hfloc : IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ f :=
    DifferentialGeometry.isLocalDiffeomorph_comp hγ
      (DifferentialGeometry.isLocalDiffeomorph_subtype_val U)
  have hfinj : Function.Injective f := fun p q h => Subtype.ext (hinj p.2 q.2 h)
  have hmf : ∀ (p : U) (z : TangentSpace 𝓘(ℝ, ℝ) p), mfderiv 𝓘(ℝ, ℝ) (𝓡 1) f p z =
      (id z : ℝ) • mfderiv 𝓘(ℝ, ℝ) (𝓡 1) γ p 1 := by
    intro p z
    have hγd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) γ (p : ℝ) :=
      hγ.contMDiff.mdifferentiableAt (by simp)
    have hvd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Subtype.val : U → ℝ) p :=
      (contMDiff_subtype_val (n := ∞) (I := 𝓘(ℝ, ℝ)) (U := U)).mdifferentiableAt
        (by simp)
    change mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (γ ∘ Subtype.val) p z = _
    rw [mfderiv_comp_apply p hγd hvd, DifferentialGeometry.mfderiv_subtype_val_apply]
    have h := (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) γ p).map_smul (id z : ℝ)
      (1 : TangentSpace 𝓘(ℝ, ℝ) (p : ℝ))
    have h1 : ((id z : ℝ) • (1 : TangentSpace 𝓘(ℝ, ℝ) (p : ℝ))) = z := mul_one (id z : ℝ)
    rw [h1] at h
    exact h
  have hmetric : ∀ (p : U) (v w : TangentSpace 𝓘(ℝ, ℝ) p),
      gU.inner p v w = g.inner (f p) (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) f p v)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) f p w) := by
    intro p v w
    have hu' : g.inner (f p) (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) γ p 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) γ p 1) = 1 := hunit p
    rw [hmf p v, hmf p w, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul, hu',
      mul_one]
    have hin : ∀ z z' : ℝ, (inner ℝ z z' : ℝ) = z' * z := fun z z' => by simp
    exact hin v w
  have hmap :=
    Geometry.Measure.riemannianVolumeMeasure_map_of_injective_local_isometry
    gU g f hfloc hfinj hmetric
  have hval := DifferentialGeometry.Geometry.Measure.riemannianVolumeMeasure_map_restrictOpen
    (DifferentialGeometry.euclideanMetric (E := ℝ)) U
  dsimp only at hval
  have heucl := riemannianVolumeMeasure_euclideanMetric (E := ℝ)
  have hγmeas : Measurable γ := hγ.contMDiff.continuous.measurable
  have hvalmeas : Measurable (Subtype.val : U → ℝ) := continuous_subtype_val.measurable
  calc Measure.map γ (volume.restrict (Ioo a b))
      = Measure.map γ (Measure.map (Subtype.val : U → ℝ)
          (riemannianVolumeMeasure 𝓘(ℝ, ℝ) U gU)) := by
        rw [hval, heucl]
        rfl
    _ = Measure.map f (riemannianVolumeMeasure 𝓘(ℝ, ℝ) U gU) :=
        Measure.map_map hγmeas hvalmeas
    _ = (riemannianVolumeMeasure (𝓡 1) N g).restrict (γ '' Ioo a b) := by
        rw [hmap, range_comp, Subtype.range_coe]
        rfl

/-- **Child 3.** The volume identity of an arc-length circle. -/
theorem arcLengthCircle_volume_eq (g : SmoothRiemannianMetric (𝓡 1) N) {T : ℝ} (hT : 0 < T)
    {γ : ℝ → N} (hγ : IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ γ)
    (hper : Function.Periodic γ T) (hinj : InjOn γ (Ico 0 T))
    (hunit : ∀ θ : ℝ, g.inner (γ θ) (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) γ θ 1)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) γ θ 1) = 1) :
    letI : MeasurableSpace N := borel N
    (riemannianVolumeMeasure (𝓡 1) N g).restrict (range γ) =
      Measure.map γ (volume.restrict (Ico 0 T)) := by
  let : MeasurableSpace N := borel N
  have : BorelSpace N := ⟨rfl⟩
  have hγmeas : Measurable γ := hγ.contMDiff.continuous.measurable
  have hinj' := arcLengthCircle_injOn_Ico_add hT hper hinj
  have hIoo : InjOn γ (Ioo 0 T) := hinj.mono Ioo_subset_Ico_self
  have hmid : InjOn γ (Ioo (-(T / 2)) (T / 2)) := (hinj' (-(T / 2))).mono
    (Ioo_subset_Ico_self.trans (Ico_subset_Ico_right (by linarith)))
  have hpt : riemannianVolumeMeasure (𝓡 1) N g {γ 0} = 0 := by
    have h := arcLengthCircle_map_restrict_Ioo g hγ hunit hmid
    have hmeas : MeasurableSet ({γ 0} : Set N) := isClosed_singleton.measurableSet
    have h2 := congrArg (fun μ : Measure N => μ {γ 0}) h
    rw [Measure.map_apply hγmeas hmeas, Measure.restrict_apply (hγmeas hmeas),
      Measure.restrict_apply hmeas] at h2
    have hsub : γ ⁻¹' {γ 0} ∩ Ioo (-(T / 2)) (T / 2) ⊆ {0} := by
      rintro s ⟨hs, hsI⟩
      exact hmid hsI ⟨by linarith, by linarith⟩ hs
    have h0mem : γ 0 ∈ γ '' Ioo (-(T / 2)) (T / 2) := ⟨0, ⟨by linarith, by linarith⟩, rfl⟩
    have hin : {γ 0} ∩ γ '' Ioo (-(T / 2)) (T / 2) = {γ 0} :=
      inter_eq_left.2 (singleton_subset_iff.2 h0mem)
    rw [hin] at h2
    rw [← h2]
    exact measure_mono_null hsub Real.volume_singleton
  have hrange : range γ = {γ 0} ∪ γ '' Ioo 0 T := by
    rw [arcLengthCircle_range_eq_image_Ico hT hper, ← Ioo_insert_left hT, image_insert_eq,
      insert_eq]
  rw [hrange, Measure.restrict_congr_set
      (union_ae_eq_right_of_ae_eq_empty (ae_eq_empty.2 hpt)),
    Measure.restrict_congr_set (Ioo_ae_eq_Ico (μ := volume)).symm,
    arcLengthCircle_map_restrict_Ioo g hγ hunit hIoo]

end Volume

/-! ### Assembly -/

universe v

theorem arcLengthCircleStatement : ArcLengthCircleStatement.{v} := by
  intro N _ _ _ _ _ g x
  have : LocallyConnectedSpace N :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) N
  let C : TopologicalSpace.Opens N := ⟨connectedComponent x, isOpen_connectedComponent⟩
  have : CompactSpace C :=
    isCompact_iff_compactSpace.mp (isClosed_connectedComponent (x := x)).isCompact
  have : ConnectedSpace C :=
    isConnected_iff_connectedSpace.mp (isConnected_connectedComponent (x := x))
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := by simp
  obtain ⟨u, hu, hunit⟩ := arcLengthCircle_exists_unit_vectorField (M := C) hdim
    (g.restrictOpen C)
  have hne : ∀ y, u y ≠ 0 := by
    intro y hy
    have h := hunit y
    rw [hy] at h
    simp at h
  obtain ⟨T, hT, γC, h0, hper, hinj, hsurj, hloc, hderiv⟩ :=
    arcLengthCircle_exists_periodic_orbit hdim u hu hne ⟨x, mem_connectedComponent⟩
  let γ : ℝ → N := Subtype.val ∘ γC
  have hγloc : IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ γ :=
    DifferentialGeometry.isLocalDiffeomorph_comp
      (DifferentialGeometry.isLocalDiffeomorph_subtype_val C) hloc
  have hmf : ∀ θ, mfderiv 𝓘(ℝ, ℝ) (𝓡 1) γ θ 1 = u (γC θ) := by
    intro θ
    have hγd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) γC θ := hloc.contMDiff.mdifferentiableAt (by simp)
    have hvd : MDifferentiableAt (𝓡 1) (𝓡 1) (Subtype.val : C → N) (γC θ) :=
      (contMDiff_subtype_val (n := ∞) (I := 𝓡 1) (U := C)).mdifferentiableAt (by simp)
    rw [show γ = Subtype.val ∘ γC from rfl, mfderiv_comp_apply θ hvd hγd, hderiv θ,
      DifferentialGeometry.mfderiv_subtype_val_apply]
  have hunitγ : ∀ θ : ℝ, g.inner (γ θ) (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) γ θ 1)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) γ θ 1) = 1 := by
    intro θ
    rw [hmf θ]
    exact hunit (γC θ)
  have hperγ : Function.Periodic γ T := fun t => congrArg Subtype.val (hper t)
  have hinjγ : InjOn γ (Ico 0 T) := Subtype.val_injective.comp_injOn hinj
  refine ⟨T, γ, congrArg Subtype.val h0, hT, hperγ, hinjγ, hγloc.contMDiff, hunitγ, ?_,
    arcLengthCircle_volume_eq g hT hγloc hperγ hinjγ hunitγ⟩
  have h0' : γ 0 = x := congrArg Subtype.val h0
  rw [h0', range_comp, hsurj.range_eq, image_univ, Subtype.range_coe]
  rfl

end RicciFlow.Analysis.Manifold
