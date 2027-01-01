import IndexTheory.Index.S06GlueJoined
import IndexTheory.Index.S06GlueLocal
import IndexTheory.Index.S06GlueChart
import IndexTheory.Index.S06Regularity
import IndexTheory.Index.OrientableAtlasNearOfGlobal
import Mathlib.Tactic.Linter

/-!
# S06 glue, step F: the witness atlas is orientable near compact sets

Assembly of the S06 glue. Given Air's interface `S06FieldInterface.KernelOrientationNear` for
the SW-shaped maps, every witness atlas of Codex's irreducible quotient locus is orientable near
compact sets (`ActualLocalOrientationObstruction.OrientableAtlasNear`).

* `isLocallyConstant_chartOrientation` (generic): a continuous kernel-orientation field over
  `O ∩ equationFiber f g η` (with `O` open and its fibre part circle-invariant) orients every open
  set `U` of the locus all of whose representatives lie in `O`. At `y ∈ U` the orientation is the
  chart field (`S06GlueField.chartField`) of the witness `w y`, at the parameter
  `(w y).chart y`, pushed to the Euclidean model by Codex's fixed coordinates. Local constancy
  combines steps C (`S06GlueChart.tangentCoordChange_eq`), A + C′
  (`S06GlueField.chartField_transition`) and B (`S06GlueLocal.chartField_eventually_eq`).
* `orientableAtlasNear_of_kernelField` (SW shape): steps D and E (`S06Regularity`) lift a
  compact `K` to the premises of `KernelOrientationNear`, steps A0 and G (`S06GlueJoined`) put
  Air's package in Codex's joined form, and the generic theorem concludes.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false

namespace IndexTheory.Index.S06GlueAssembly
open Set Topology Bundle Module Filter
open GivenKernelOrientationSection
attribute [local instance] DifferentialGeometry.VectorBundle.orientationTopology
open scoped Manifold ContDiff
open RegularFiberQuotientPatch RegularFiberQuotientCompatibility PositivePhaseChartData
open SplitSubmersionLevelSet RegularPhaseSlice IrreducibleQuotientManifold
open PhaseEquationKernelOrder PhaseFiberTangentCoordinates PhysicalEquivariantDerivative
open S06GlueField S06FieldInterface SmoothHomologicalOrientation

variable {P E F Z : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F] [CompleteSpace F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Transport of orientations through a conjugated linear equivalence. -/
theorem map_conj {M N M' N' : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
    [AddCommGroup M'] [Module ℝ M'] [AddCommGroup N'] [Module ℝ N'] {ι : Type*}
    (e₁ : M ≃ₗ[ℝ] N) (T : M ≃ₗ[ℝ] M') (e₂ : M' ≃ₗ[ℝ] N') (X : Orientation ℝ M ι) :
    Orientation.map ι (e₁.symm.trans (T.trans e₂)) (Orientation.map ι e₁ X) =
      Orientation.map ι e₂ (Orientation.map ι T X) := by
  have k1 : Orientation.map ι (e₁.symm.trans (T.trans e₂)) (Orientation.map ι e₁ X) =
      Orientation.map ι (e₁.trans (e₁.symm.trans (T.trans e₂))) X :=
    DFunLike.congr_fun (StableOrientationChoice.orientation_map_trans ι e₁ _) X
  have k2 : Orientation.map ι e₂ (Orientation.map ι T X) = Orientation.map ι (T.trans e₂) X :=
    DFunLike.congr_fun (StableOrientationChoice.orientation_map_trans ι T e₂) X
  have k3 : e₁.trans (e₁.symm.trans (T.trans e₂)) = T.trans e₂ := by
    apply LinearEquiv.ext
    intro v
    simp
  rw [k1, k2, k3]

omit [CompleteSpace P] [IsScalarTower ℝ ℂ E] [CompleteSpace E] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ F] [CompleteSpace F] in
/-- The parameter of a quotient point in a witness chart lies in the parameter domain, and its
parametrized representative is a representative of the point. -/
theorem witness_parameter {f : P × E → F} {g : P × E → Z} {u : E} {η : Z}
    {act : MulAction Circle (equationFiber f g η)} {k : ℤ}
    {q : IrreducibleQuotientLocus.locus u act} (W : Witness act k q)
    {q' : UniversalCircleQuotient4.orbitQuotient act} (hq' : q' ∈ W.chart.source) :
    ∃ hv : W.chart q' ∈ parameterDomain W.data.chart ((0,0),η),
      @Quotient.mk (equationFiber f g η) (@MulAction.orbitRel Circle _ _ act)
        ⟨parametrization W.data.chart ((0,0),η) (W.chart q'),
          parametrization_mem_fiber W.data η hv⟩ = q' := by
  have hv : W.chart q' ∈ parameterDomain W.data.chart ((0,0),η) := by
    rw [← W.spec.2.1]
    exact W.chart.map_source hq'
  refine ⟨hv, ?_⟩
  have h := W.spec.2.2.2 ⟨W.chart q', hv⟩
  rw [W.chart.left_inv hq'] at h
  exact (congrArg _ (Subtype.ext rfl)).trans h.symm

omit [CompleteSpace P] [CompleteSpace E] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [CompleteSpace F] in
/-- The dimension count: the kernel of the joined equation at a parametrized point of an
actual phase chart is one more than the dimension of the chart's kernel. -/
theorem one_add_finrank_eq {V Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {f : P × E → F} {g : P × E → Z} {u ψ : E} {a : P × E}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (A : Data f g u ψ a) (η : Z)
    (U : Circle →* (F × Z) ≃ₗᵢ[ℝ] (F × Z))
    (heq : ∀ (z : Circle) (x : P × E),
      joined f g η (UniversalCircle4.shiftCircle u z x) = U z (joined f g η x))
    (S : Set (P × E))
    (eK : ∀ x : ↥S, V ≃L[ℝ] (fderiv ℝ (joined f g η) x.val).ker)
    {n : ℕ} (hdim : Module.finrank ℝ V = n)
    (cA : (derivative f g u ψ a).ker ≃L[ℝ] Y)
    {v : (derivative f g u ψ a).ker} (hv : v ∈ parameterDomain A.chart ((0,0),η))
    (hxS : parametrization A.chart ((0,0),η) v ∈ S) :
    1 + Module.finrank ℝ Y = n := by
  have hd := (PhaseFiberKernelTransport.joined_contDiff f g hf hg η).differentiable (by simp)
  let sp := OrbitDirectionKernelSplit.split
    (fderiv ℝ (joined f g η) (parametrization A.chart ((0,0),η) v))
    (phaseFunctional (innerSL ℂ ψ))
    (orbitVector ((parametrization A.chart ((0,0),η) v).1,
      u + (parametrization A.chart ((0,0),η) v).2))
    (orbit_tangent (joined f g η) u (hd _) (joined_parametrization A η hv) U heq)
    (phase_orbitVector_ne A η hv)
  let tC := tangentCoordinates f g hf hg u (innerSL ℂ ψ) A.chart A.chart_eq A.inverse_smooth η hv
  let e : V ≃L[ℝ] ℝ × Y := (eK ⟨_, hxS⟩).trans
    (sp.symm.trans ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (tC.symm.trans cA)))
  have h := e.toLinearEquiv.finrank_eq
  rw [Module.finrank_prod, Module.finrank_self] at h
  omega

omit [CompleteSpace P] [CompleteSpace E] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [CompleteSpace F] in
/-- **Step F, generic form.** A continuous kernel-orientation field over `O ∩ equationFiber f g η`,
with `O` open and its fibre part circle-invariant, gives a locally constant tangent orientation
of the witness atlas on every open set `Uo` of the locus all of whose representatives lie in
`O`. -/
theorem isLocallyConstant_chartOrientation {V κ : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {f : P × E → F} {g : P × E → Z} {u : E} {η : Z}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hS : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ equationFiber f g η ↔
      x ∈ equationFiber f g η)
    (act : MulAction Circle (equationFiber f g η))
    (hc : @ContinuousSMul Circle (equationFiber f g η) act.toSMul _ _)
    (ha : ∀ (z : Circle) (x : equationFiber f g η),
      (@SMul.smul Circle _ act.toSMul z x).val = UniversalCircle4.shiftCircle u z x.val)
    (k : ℤ) (w : ∀ q : IrreducibleQuotientLocus.locus u act, Witness act k q)
    (U : Circle →* (F × Z) ≃ₗᵢ[ℝ] (F × Z))
    (heq : ∀ (z : Circle) (x : P × E),
      joined f g η (UniversalCircle4.shiftCircle u z x) = U z (joined f g η x))
    (O : Set (P × E)) (hOo : IsOpen O)
    (hO : ∀ (z : Circle) x, x ∈ O ∩ equationFiber f g η →
      UniversalCircle4.shiftCircle u z x ∈ O)
    (ZK : VectorBundleCore ℝ ↥(O ∩ equationFiber f g η) V κ)
    (eK : ∀ x : ↥(O ∩ equationFiber f g η), V ≃L[ℝ] (fderiv ℝ (joined f g η) x.val).ker)
    (HK : ZK.TotalSpace ≃ₜ StabilizedKernelAtlas.ActualTotal
      (fun x : ↥(O ∩ equationFiber f g η) => fderiv ℝ (joined f g η) x.val))
    (hbase : ∀ z, (HK z).val.1 = z.1)
    (he : ∀ x w, (HK ⟨x,w⟩).val.2 = (eK x w : P × E))
    {n : ℕ} (hdim : Module.finrank ℝ V = n)
    (oK : ∀ x : ↥(O ∩ equationFiber f g η),
      Orientation ℝ (fderiv ℝ (joined f g η) x.val).ker (Fin n))
    (hoK : Continuous (sectionRay
      (fun x : ↥(O ∩ equationFiber f g η) => fderiv ℝ (joined f g η) x.val) ZK eK hdim oK))
    (Uo : TopologicalSpace.Opens (openLocus (u := u) act hc))
    (hUo : ∀ q ∈ Uo, ∀ x : equationFiber f g η,
      @Quotient.mk (equationFiber f g η) (@MulAction.orbitRel Circle _ _ act) x = q.val →
        x.val ∈ O) :
    letI := chartedSpace act hc k w
    ∀ [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * k - 1).toNat)) 1 (openLocus (u := u) act hc)],
      ∃ o : ∀ y : Uo, Orientation ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * k - 1).toNat)) y)
          (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * k - 1).toNat)))),
        IsLocallyConstantOrientation o := by
  let _ := chartedSpace act hc k w
  intro _
  classical
  let Eu := EuclideanSpace ℝ (Fin (2 * k - 1).toNat)
  let m := Module.finrank ℝ Eu
  let cW : ∀ q : openLocus (u := u) act hc,
      (derivative f g u (u + (w q).center.val.2) (w q).center.val).ker ≃L[ℝ] Eu := fun q =>
    PositivePhaseFixedModel.coordinates (w q).data k (w q).index_eq
  let bW : ∀ q : openLocus (u := u) act hc,
      Module.Basis (Fin m) ℝ (derivative f g u (u + (w q).center.val.2) (w q).center.val).ker :=
    fun q => (Module.finBasis ℝ Eu).map (cW q).symm.toLinearEquiv
  have hpar := fun q : openLocus (u := u) act hc => witness_parameter (w q) (w q).covers
  have hvq : ∀ q : openLocus (u := u) act hc,
      (w q).chart q.val ∈ parameterDomain (w q).data.chart ((0,0),η) := fun q => (hpar q).1
  have hxq : ∀ y : Uo,
      parametrization (w y.val).data.chart ((0,0),η) ((w y.val).chart y.val.val) ∈ O :=
    fun y => hUo y.val y.property _ (hpar y.val).2
  have hdq : ∀ y : Uo, 1 + m = n := fun y =>
    one_add_finrank_eq hf hg (w y.val).data η U heq (O ∩ equationFiber f g η) eK hdim (cW y.val)
      (hvq y.val) ⟨hxq y, parametrization_mem_fiber _ η (hvq y.val)⟩
  let σ : 1 + m = n → Fin 1 ⊕ Fin m ≃ Fin n := fun h => finSumFinEquiv.trans (finCongr h)
  let cf : ∀ y : Uo,
      Orientation ℝ (derivative f g u (u + (w y.val).center.val.2) (w y.val).center.val).ker
        (Fin m) := fun y =>
    chartField hf hg (w y.val).data η U heq O oK (bW y.val) (σ (hdq y))
      ((w y.val).chart y.val.val) (hvq y.val) (hxq y)
  refine ⟨fun y => Orientation.map (Fin m) (cW y.val).toLinearEquiv (cf y), ?_⟩
  intro p
  let wp := w p.val
  have hB := S06GlueLocal.chartField_eventually_eq hf hg wp.data η U heq O hOo ZK eK HK hbase he
    hdim oK hoK (bW p.val) (σ (hdq p)) (hvq p.val) (hxq p)
  have hφ : ContinuousAt (fun x : Uo => wp.chart x.val.val) p := by
    have h1 : ContinuousAt wp.chart p.val.val := wp.chart.continuousAt wp.covers
    exact h1.comp (f := fun x : Uo => x.val.val)
      (continuous_subtype_val.comp continuous_subtype_val).continuousAt
  have hev := (hφ.eventually hB).and
    ((chartAt Eu p).open_source.mem_nhds (mem_chart_source Eu p))
  obtain ⟨t, ht, hto, hpt⟩ := mem_nhds_iff.mp hev
  refine ⟨t, fun x hx => (ht hx).2, hto, hpt, fun x hx => ?_⟩
  obtain ⟨⟨hvx', hxx', hcfx⟩, hxs0⟩ := ht hx
  have hxs : x ∈ (chartAt Eu p).source := hxs0
  let wx := w x.val
  have hxs' : x.val ∈ (chartAt Eu p.val).source :=
    (OrientableAtlasNearOfGlobal.mem_chartAt_source_opens Uo).1 hxs
  have hxsrc : x.val.val ∈ wp.chart.source := by
    have h1 : x.val ∈ (wp.fixedChart.subtypeRestr (s := openLocus (u := u) act hc)
      ⟨p.val⟩).source := hxs'
    rw [OpenPartialHomeomorph.subtypeRestr_source] at h1
    have h2 : x.val.val ∈ wp.fixedChart.source := h1
    rwa [Witness.fixedChart, FixedQuotientAtlas.chart_source] at h2
  have hvqx : wx.chart x.val.val ∈ (wx.chart.symm.trans wp.chart).source := by
    refine ⟨wx.chart.map_source wx.covers, ?_⟩
    change wx.chart.symm (wx.chart x.val.val) ∈ wp.chart.source
    rw [wx.chart.left_inv wx.covers]
    exact hxsrc
  obtain ⟨T, hT, hv', hxO', hmapT⟩ := chartField_transition hf hg wx.data wp.data η hS act ha
    wx.chart wp.chart wx.spec wp.spec U heq O hO ZK eK HK hbase he hdim oK hoK
    (bW x.val) (bW p.val) (σ (hdq p)) hvqx (hvq x.val) (hxq x)
  have htv : (wx.chart.symm.trans wp.chart) (wx.chart x.val.val) = wp.chart x.val.val := by
    change wp.chart (wx.chart.symm (wx.chart x.val.val)) = _
    rw [wx.chart.left_inv wx.covers]
  let gx : Eu ≃ₗ[ℝ] Eu :=
    ((trivializationAt Eu (TangentSpace 𝓘(ℝ, Eu)) p).continuousLinearEquivAt ℝ x
      (by simpa only [TangentBundle.trivializationAt_baseSet] using hxs)).toLinearEquiv
  let gp : Eu ≃ₗ[ℝ] Eu :=
    ((trivializationAt Eu (TangentSpace 𝓘(ℝ, Eu)) p).continuousLinearEquivAt ℝ p
      (by simpa only [TangentBundle.trivializationAt_baseSet] using
        (mem_chart_source Eu p))).toLinearEquiv
  show Orientation.map (Fin m) gx (Orientation.map (Fin m) (cW x.val).toLinearEquiv (cf x)) =
    Orientation.map (Fin m) gp (Orientation.map (Fin m) (cW p.val).toLinearEquiv (cf p))
  have hgp : gp = LinearEquiv.refl ℝ Eu := by
    apply LinearEquiv.ext
    intro v
    exact (OrientedAtlasCriterion.trivializationAt_apply_eq_coordChange
      (mem_chart_source Eu p) v).trans
      (tangentCoordChange_self (by rw [extChartAt_source]; exact mem_chart_source Eu p))
  have hgx : gx = (cW x.val).toLinearEquiv.symm.trans
      (T.toLinearEquiv.trans (cW p.val).toLinearEquiv) := by
    apply LinearEquiv.ext
    intro v
    refine (OrientedAtlasCriterion.trivializationAt_apply_eq_coordChange hxs v).trans ?_
    rw [OrientableAtlasNearOfGlobal.tangentCoordChange_opens Uo x p,
      S06GlueChart.tangentCoordChange_eq act hc k w x.val p.val, hT]
    rfl
  rw [hgp, Orientation.map_refl, Equiv.refl_apply, hgx, map_conj]
  congr 1
  exact hmapT.trans ((chartField_congr hf hg wp.data η U heq O oK (bW p.val) (σ (hdq p)) htv
    hv' hxO' hvx' hxx').trans hcfx)

omit [CompleteSpace P] [CompleteSpace E] [CompleteSpace F] in
/-- **Step F: the S06 glue theorem.** For the SW-shaped maps of
`LiteralShapeNonpositivityNear.index_nonpos_of_literal_shapes`, Air's interface
`KernelOrientationNear` at every value gives `OrientableAtlasNear` for every value, every
invariance proof and every witness family. This is the `horient` premise of
`index_nonpos_of_literal_shapes`. -/
theorem orientableAtlasNear_of_kernelField
    (G : P × E → F) (f1 : P × E → Z) (D : P → E →L[ℂ] F)
    (L : P →L[ℝ] Z) (B : E →L[ℝ] E →L[ℝ] Z) (c : Z) (u : E)
    (hG : G=fun x => D x.1 (u+x.2))
    (hf1 : f1=fun x => B (u+x.2) (u+x.2)-(c+L x.1))
    (hg : ContDiff ℝ ∞ G)
    (hinv : ∀ (z : Circle) v, B ((z : ℂ) • v) ((z : ℂ) • v)=B v v) (k : ℤ)
    (hfield : ∀ η : Z, KernelOrientationNear G f1 u η) :
    ∀ (η : Z) (hs : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ equationFiber G f1 η ↔
        x ∈ equationFiber G f1 η)
      (w : ∀ q : IrreducibleQuotientLocus.locus u (RegularFiberQuotientChart.physicalAction G f1 u η hs),
        Witness (RegularFiberQuotientChart.physicalAction G f1 u η hs) k q),
      ActualLocalOrientationObstruction.OrientableAtlasNear (u := u)
        (RegularFiberQuotientChart.physicalAction G f1 u η hs)
        (RegularFiberQuotientChart.physicalAction_continuous G f1 u η hs) k w := by
  intro η hs w
  let _ := chartedSpace (RegularFiberQuotientChart.physicalAction G f1 u η hs)
    (RegularFiberQuotientChart.physicalAction_continuous G f1 u η hs) k w
  intro _ K hK
  obtain ⟨Kup, hKc, hKsub, hKnz, hKinv, hKsurj, hKcov⟩ :=
    S06Regularity.exists_regular_compact_lift G f1 D L B c u hG hf1 hg hinv η hs k w K hK
  obtain ⟨O, hOo, hKO, -, hOinv, hpkg⟩ := hfield η Kup hKc hKsub hKnz hKinv hKsurj
  have hf1s := S06GlueJoined.contDiff_curvature f1 L B c u hf1
  obtain ⟨n, ZK, eK, HK, oK, hbase, he, hoK⟩ :=
    S06GlueJoined.continuousKernelOrientation_joined G f1 η (hg.differentiable (by simp))
      (hf1s.differentiable (by simp)) _ hpkg
  obtain ⟨Uo, hKU, -, hUo⟩ :=
    S06Regularity.exists_open_image G f1 u η hs K Kup hKcov hOo hKO hOinv
  obtain ⟨o, ho⟩ := isLocallyConstant_chartOrientation hg hf1s hs _ _ (fun _ _ => rfl) k w
    (OriginalProductCircleAction.fixedSecond F Z)
    (S06GlueJoined.joined_shift G f1 D L B c u hG hf1 hinv η) O hOo hOinv ZK eK HK hbase he
    (by simp) oK hoK Uo hUo
  exact ⟨Uo, hKU, o, ho⟩

/-- **Index nonpositivity with S06 supplied by the kernel field.** This is
`LiteralShapeNonpositivityNear.index_nonpos_of_literal_shapes` with the orientation premise
`horient` replaced by Air's interface `KernelOrientationNear` at every value. -/
theorem index_nonpos_of_kernelField
    (G : P × E → F) (f1 f2 : P × E → Z) (D : P → E →L[ℂ] F)
    (L : P →L[ℝ] Z) (B : E →L[ℝ] E →L[ℝ] Z) (c : Z) (u : E)
    (hG : G=fun x => D x.1 (u+x.2))
    (hf1 : f1=fun x => B (u+x.2) (u+x.2)-(c+L x.1))
    (hg : ContDiff ℝ ∞ G)
    (hB : ∀ v w, B v w=B w v)
    (hinv : ∀ (z : Circle) v, B ((z : ℂ) • v) ((z : ℂ) • v)=B v v)
    (T3 : Z →L[ℝ] P)
    (hr : L.comp T3=ContinuousLinearMap.id ℝ Z)
    (hl : T3.comp L=ContinuousLinearMap.id ℝ P) (k : ℤ)
    (hsel : ∀ W : Set Z, IsOpen W → W.Nonempty → ∃ z ∈ W,
      LiteralShapeNonpositivityNear.RegularAt G f1 u z ∧
        LiteralShapeNonpositivityNear.RegularAt G f2 u z)
    (hred : ∀ z : Z, LiteralShapeNonpositivityNear.RegularAt G f2 u z → 0 < k →
      (D (T3 (-z-c))).IsFredholm ∧ Function.Surjective (D (T3 (-z-c))) ∧
        FiniteDimensional ℂ (D (T3 (-z-c))).ker ∧
        (Module.finrank ℂ (D (T3 (-z-c))).ker : ℤ) = k ∧ ∃ v, v ≠ 0 ∧ D (T3 (-z-c)) v = 0)
    (hman : LiteralShapeNonpositivityNear.ManifoldsAt G f1 D u hG
      (LiteralShapeNonpositivityNear.curvature_shift_invariant f1 L B c u hf1 hinv) k)
    (hcompact : ∀ η : Z, IsCompact {x | G x=0 ∧ f1 x=η})
    (hfield : ∀ η : Z, KernelOrientationNear G f1 u η) :
    k ≤ 0 :=
  LiteralShapeNonpositivityNear.index_nonpos_of_literal_shapes G f1 f2 D L B c u hG hf1 hg hB
    hinv T3 hr hl k hsel hred hman hcompact
    (orientableAtlasNear_of_kernelField G f1 D L B c u hG hf1 hg hinv k hfield)

end IndexTheory.Index.S06GlueAssembly

#lint- only unusedArguments simpNF checkType synTaut
