import RicciFlow.VolumeDichotomy.CylindricalRicciLimit
import RicciFlow.VolumeDichotomy.CenteredLimitMetricEvaluation
import RicciFlow.VolumeDichotomy.CenteredRankOneNormalization
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalIterCov

/-! # Ambient Ricci norm convergence in actual centered charts -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

section Convergence
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- Smooth metric convergence controls the full ambient Ricci square. -/
theorem centeredLimit_ricci_square_tendsto
    (G : ℕ → SmoothRiemannianMetric I M) (g gRef : SmoothRiemannianMetric I M)
    (hc : MetricCInfConvergenceOnCompacts G g gRef) (x : M) :
    Tendsto (fun n => normSq0S (G n) x 2 (metricRicciAt (G n) x)) atTop
      (𝓝 (normSq0S g x 2 (metricRicciAt g x))) := by
  apply tendsto_normSq0S_of_chart_components G g x (fun n => metricRicciAt (G n) x)
    (metricRicciAt g x)
  · intro i j
    exact centeredLimit_inner_tendsto G g gRef hc x _ _ _ _
      tendsto_const_nhds tendsto_const_nhds
  · intro slots
    have hv : (fun j : Fin 2 => chartBasisVecFiber (I := I) x (slots j) x) =
        vec2 (I := I) (chartBasisVecFiber (I := I) x (slots 0) x)
          (chartBasisVecFiber (I := I) x (slots 1) x) := by
      funext j
      fin_cases j <;> rfl
    simpa only [hv,metricRicciAt_apply_eq_ricciTensor] using
      centeredLimit_ricci_tendsto G g gRef hc x _ _ _ _
        tendsto_const_nhds tendsto_const_nhds

variable {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]

omit [SigmaCompactSpace M] in
/-- The full ambient Ricci square is unchanged by a genuine local isometry. -/
theorem ricci_square_localPullMetric
    (g : SmoothRiemannianMetric I N) (φ : M → N)
    (hφ : IsLocalDiffeomorph I I ∞ φ) (x : M) :
    normSq0S (localPullMetric g φ hφ) x 2
      (metricRicciAt (localPullMetric g φ hφ) x) =
      normSq0S g (φ x) 2 (metricRicciAt g (φ x)) := by
  have h := Geometry.Tensor.normSq0S_iterCov_localPullMetric g φ hφ
    (metricRicci (localPullMetric g φ hφ)) (metricRicci g)
    (fun y v => Geometry.Tensor.metricRicciAt_localPullMetric g φ hφ y v) 0 x
  simpa [iterCov,metricRicci_apply] using h

omit [SigmaCompactSpace M] [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
/-- A complete orthonormal four-frame is a basis for the actual tangent space. -/
theorem basis_of_orthonormal_four_frame (g : SmoothRiemannianMetric I M) (x : M)
    (hdim : Module.finrank ℝ E = 4) (b : Fin 4 → TangentSpace I x)
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) :
    ∃ B : Module.Basis (Fin 4) ℝ (TangentSpace I x), ∀ i, B i = b i := by
  have hli : LinearIndependent ℝ b :=
    LinearMap.BilinForm.linearIndependent_of_iIsOrtho
      (B := (g.inner x).toBilinForm) (fun i j hij => by
        change g.inner x (b i) (b j) = 0
        simp [hb,hij])
      (fun i => by simp [hb])
  have hcard : Fintype.card (Fin 4) = Module.finrank ℝ (TangentSpace I x) := by
    rw [Fintype.card_fin,
      (tangentSpaceModelContinuousLinearEquiv (I := I) x).toLinearEquiv.finrank_eq]
    exact hdim.symm
  exact ⟨basisOfLinearIndependentOfCardEqFinrank hli hcard,
    fun i => congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli hcard) i⟩

end Convergence

section Product
variable {E F H K N M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  [I.Boundaryless] [J.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M] [T2Space M]

/-- In a genuine line product the pushed line direction is Ricci-null. -/
theorem ricci_normal_zero_of_flat_line_chart
    (g : SmoothRiemannianMetric I N) (G : SmoothRiemannianMetric J M)
    (O : TopologicalSpace.Opens ℝ) (φ : N × O → M)
    (hφ : IsLocalDiffeomorph (I.prod 𝓘(ℝ, ℝ)) J ∞ φ)
    (hprod : localPullMetric G φ hφ = g.prod ((euclideanMetric (E := ℝ)).restrictOpen O))
    (q : N × O) (w : TangentSpace J (φ q)) :
    ricciTensor G (φ q) (mfderiv (I.prod 𝓘(ℝ, ℝ)) J φ q (0, 1)) w = 0 := by
  let e := hφ.mfderivToContinuousLinearEquiv (by simp) q
  have he (v : TangentSpace (I.prod 𝓘(ℝ, ℝ)) q) :
      e v = mfderiv (I.prod 𝓘(ℝ, ℝ)) J φ q v := by
    rw [← hφ.mfderivToContinuousLinearEquiv_coe (by simp)]
    rfl
  have hw : w = mfderiv (I.prod 𝓘(ℝ, ℝ)) J φ q (e.symm w) := by
    rw [← he,e.apply_symm_apply]
  rw [hw,← ricciTensor_localPull G φ hφ,hprod,ricciTensor_productMetric]
  simp only [ContinuousLinearMap.map_zero,zero_apply,zero_add]
  rw [ricciTensor_apply_basisSum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [riemannOp_eq_zero_of_finrank_le_one _ (by simp : Module.finrank ℝ ℝ ≤ 1)]
  simp

omit [J.Boundaryless] in
/-- Every radial curvature slot vanishes in a genuine line product. -/
theorem rm_normal_zero_of_flat_line_chart
    (g : SmoothRiemannianMetric I N) (G : SmoothRiemannianMetric J M)
    (O : TopologicalSpace.Opens ℝ) (φ : N × O → M)
    (hφ : IsLocalDiffeomorph (I.prod 𝓘(ℝ, ℝ)) J ∞ φ)
    (hprod : localPullMetric G φ hφ = g.prod ((euclideanMetric (E := ℝ)).restrictOpen O))
    (q : N × O) (v w : TangentSpace J (φ q)) :
    metricRm04 G (φ q) ![mfderiv (I.prod 𝓘(ℝ, ℝ)) J φ q (0, 1),v,w,
      mfderiv (I.prod 𝓘(ℝ, ℝ)) J φ q (0, 1)] = 0 := by
  let e := hφ.mfderivToContinuousLinearEquiv (by simp) q
  have he (u : TangentSpace (I.prod 𝓘(ℝ, ℝ)) q) :
      e u = mfderiv (I.prod 𝓘(ℝ, ℝ)) J φ q u := by
    rw [← hφ.mfderivToContinuousLinearEquiv_coe (by simp)]
    rfl
  have hv : v = mfderiv (I.prod 𝓘(ℝ, ℝ)) J φ q (e.symm v) := by
    rw [← he,e.apply_symm_apply]
  have hw : w = mfderiv (I.prod 𝓘(ℝ, ℝ)) J φ q (e.symm w) := by
    rw [← he,e.apply_symm_apply]
  change metricRm04StandardAt G (φ q)
    (mfderiv (I.prod 𝓘(ℝ, ℝ)) J φ q (0, 1)) v w
      (mfderiv (I.prod 𝓘(ℝ, ℝ)) J φ q (0, 1)) = 0
  rw [hv,hw,← metricRm04StandardAt_localPullMetric G φ hφ,hprod]
  change metricRm04At (g.prod ((euclideanMetric (E := ℝ)).restrictOpen O)) q
    ![(0,1),e.symm v,e.symm w,(0,1)] = 0
  rw [metricRm04At_productMetric_apply,
    metricRm04At_eq_zero_of_finrank_le_one _ (by simp : Module.finrank ℝ ℝ ≤ 1)]
  simp only [zero_apply,add_zero]
  apply (metricRm04At g q.1).map_coord_zero (0 : Fin 4)
  rfl

end Product

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

/-- An actual centered chart transfers its full limiting Ricci square to the
original centers, with each original scalar serving as its normalization. -/
theorem CenteredSmoothFlowChart.center_ricci_ratio_tendsto
    (hn : normalizedGradientRicciSoliton g f) (p : ℕ → M)
    (hp : ∀ n, 0 < metricScalarAt g (p n)) {a b r R : ℝ} {hab : a ≤ b}
    (c : CenteredSmoothFlowChart (fun n => scalarBlowupMetric hn (hp n)) p a b hab r R)
    (ht : 0 ∈ Icc a b) :
    Tendsto (fun n => normSq0S g (p (c.seq n)) 2 (metricRicciAt g (p (c.seq n))) /
      metricScalarAt g (p (c.seq n)) ^ 2) atTop
      (𝓝 (normSq0S (c.flow.base.metric 0) c.domain.basepoint 2
        (metricRicciAt (c.flow.base.metric 0) c.domain.basepoint))) := by
  have hc := centeredLimit_ricci_square_tendsto _ _ _ (c.metricConvergence ht)
    c.domain.basepoint
  simp only [ricci_square_localPullMetric,scalarBlowupMetric,zero_div,
    scalarCanonicalMetric,canonicalMetricFamily_zero] at hc
  simp only [metricRicciAt_scaleMetric,normSq0S_scale] at hc
  convert hc using 1
  funext n
  rw [c.center_eq n]
  simp [div_eq_mul_inv,inv_pow,mul_comm]

set_option maxHeartbeats 800000 in
-- The concrete perpendicular-model product requires additional elaboration work.
set_option backward.isDefEq.respectTransparency true in
/-- The actual centered split limit realizes the horizontal reaction as the
full ambient Ricci reaction, without an assumed radial-decay estimate. -/
theorem CenteredPotentialLine.center_ricci_reaction
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    (v : ℕ → ScalarSectionalFrame g f) {D : Matrix (Fin 3) (Fin 3) ℝ}
    (hD : Tendsto (fun n => (v n).matrix) atTop (𝓝 D))
    (hf : Tendsto (fun n => f (v n).center) atTop atTop) {h r R : ℝ} (hh : 0 < h)
    (c : CenteredSmoothFlowChart (fun n => scalarBlowupMetric hn (v n).scalar_pos)
      (fun n => (v n).center) (-h) h (by linarith) r R) (L : CenteredPotentialLine hn c) :
    2 * normSq0S (c.flow.base.metric 0) c.domain.basepoint 2
      (metricRicciAt (c.flow.base.metric 0) c.domain.basepoint) - 1 =
      -2 * (D.trace ^ 2 - (D * D).trace) := by
  have h₀ : (0 : ℝ) ∈ Ioo (-L.a) L.a := ⟨by linarith [L.a_pos],L.a_pos⟩
  have hJ : Ioo (-L.a) L.a ⊆ (RealTimeInterval.closed (-h) h (by linarith)).regular := by
    intro t ht
    change -h < t ∧ t < h
    constructor <;> linarith [L.le_chart,ht.1,ht.2]
  obtain ⟨hd,U,O,p,z,φ,hφ,F,_,hc,_,hprod,hv⟩ :=
    exists_threeFactor_patch_of_common_parallel_normal c.flow c.solution hdim h₀ hJ
      c.domain.basepoint L.open_U L.center L.V L.unit L.parallel L.dual
  let P := perpSpace (c.flow.family.metric 0) c.domain.basepoint (L.V c.domain.basepoint)
  let J := perpModel (c.flow.family.metric 0) c.domain.basepoint (L.V c.domain.basepoint)
  let : J.Boundaryless := ⟨by ext k; exact ⟨fun _ => trivial,fun _ => ⟨k,rfl⟩⟩⟩
  obtain ⟨b,hb,horth,hmat⟩ := L.center_hodge_eq_at (E := E) (M := M)
    hn v hD hf hh c (φ (p,z)) hc
  obtain ⟨B,hB⟩ := basis_of_orthonormal_four_frame (c.flow.base.metric 0) (φ (p,z))
    hdim b horth
  have hnrm : mfderiv (J.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) φ (p,z) (0,1) = B 0 :=
    (hv p z).trans (hb.symm.trans (hB 0).symm)
  have hON : ∀ i j, (c.flow.base.metric 0).inner (φ (p,z)) (B i) (B j) =
      if i = j then 1 else 0 := by simpa only [hB] using horth
  have hric (i : Fin 4) : ricciTensor (c.flow.base.metric 0) (φ (p,z)) (B 0) (B i) = 0 := by
    have hz := ricci_normal_zero_of_flat_line_chart (F.family.metric 0)
      (c.flow.base.metric 0) O φ hφ (hprod 0 h₀) (p,z) (B i)
    exact (congrArg (fun u => ricciTensor (c.flow.base.metric 0) (φ (p,z)) u (B i))
      hnrm.symm).trans hz
  have hRm (i j : Fin 3) : metricRm04 (c.flow.base.metric 0) (φ (p,z))
      ![B 0,B i.succ,B j.succ,B 0] = 0 := by
    have hz := rm_normal_zero_of_flat_line_chart (F.family.metric 0)
      (c.flow.base.metric 0) O φ hφ (hprod 0 h₀) (p,z) (B i.succ) (B j.succ)
    exact (congrArg (fun u => metricRm04 (c.flow.base.metric 0) (φ (p,z))
      ![u,B i.succ,B j.succ,u]) hnrm.symm).trans hz
  have he := scalarReaction_eq_horizontalTrace_of_radial_zero
    (c.flow.base.metric 0) (φ (p,z)) B hON hric hRm
  have hm : pointwiseHorizontalHodgeMatrix (c.flow.base.metric 0) (φ (p,z))
      (fun i => B i.succ) = D := by simpa only [hB] using hmat
  dsimp only at he
  rw [hm,hc,c.scalar_basepoint_eq_one hn (fun n => (v n).scalar_pos)
    (show (0 : ℝ) ∈ Icc (-h) h from ⟨by linarith,hh.le⟩),one_pow] at he
  exact he

/-- Along the actual chart subsequence the original ambient reaction converges
to the horizontal defect, without radial hypotheses. -/
theorem CenteredPotentialLine.center_ricci_reaction_tendsto
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    (v : ℕ → ScalarSectionalFrame g f) {D : Matrix (Fin 3) (Fin 3) ℝ}
    (hD : Tendsto (fun n => (v n).matrix) atTop (𝓝 D))
    (hf : Tendsto (fun n => f (v n).center) atTop atTop) {h r R : ℝ} (hh : 0 < h)
    (c : CenteredSmoothFlowChart (fun n => scalarBlowupMetric hn (v n).scalar_pos)
      (fun n => (v n).center) (-h) h (by linarith) r R) (L : CenteredPotentialLine hn c) :
    Tendsto (fun n => 2 * (normSq0S g (v (c.seq n)).center 2
      (metricRicciAt g (v (c.seq n)).center) /
        metricScalarAt g (v (c.seq n)).center ^ 2) - 1) atTop
      (𝓝 (-2 * (D.trace ^ 2 - (D * D).trace))) := by
  have ht := ((c.center_ricci_ratio_tendsto hn (fun n => (v n).center)
    (fun n => (v n).scalar_pos) ⟨by linarith,hh.le⟩).const_mul 2).sub_const 1
  rw [L.center_ricci_reaction hn hdim v hD hf hh c] at ht
  exact ht

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The full original admissible sequence has the ambient Ricci reaction
prescribed by its horizontal matrix limit. -/
theorem scalar_frame_ricci_reaction_tendsto_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → ProbabilityTheory.Kernel ℝ M) [∀ y, ProbabilityTheory.IsMarkovKernel (κ y)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun y t => κ y t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun y t => κ y t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ η : ℝ, 0 < η ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) η)
    (v : ℕ → ScalarSectionalFrame g f) {D : Matrix (Fin 3) (Fin 3) ℝ}
    (hD : Tendsto (fun n => (v n).matrix) atTop (𝓝 D))
    (hf : Tendsto (fun n => f (v n).center) atTop atTop)
    (hq : Tendsto (fun n => metricScalarAt g (v n).center / f (v n).center) atTop (𝓝 0)) :
    Tendsto (fun n => 2 * (normSq0S g (v n).center 2 (metricRicciAt g (v n).center) /
      metricScalarAt g (v n).center ^ 2) - 1) atTop
      (𝓝 (-2 * (D.trace ^ 2 - (D * D).trace))) := by
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ρ,_,hρ⟩ := strictMono_subseq_of_tendsto_atTop hns
  let w : ℕ → ScalarSectionalFrame g f := fun n => v (ns (ρ n))
  have hwD : Tendsto (fun n => (w n).matrix) atTop (𝓝 D) :=
    hD.comp hρ.tendsto_atTop
  have hwf : Tendsto (fun n => f (w n).center) atTop atTop := hf.comp hρ.tendsto_atTop
  have hwq : Tendsto (fun n => metricScalarAt g (w n).center / f (w n).center)
      atTop (𝓝 0) := hq.comp hρ.tendsto_atTop
  obtain ⟨_,_,_,_,_,_,hh,_,_,_,c,L,_⟩ := exists_nonnegativeThreeFactorPatch_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude hvol (fun n => (w n).center) hwf hwq
  exact ⟨ρ ∘ c.seq,L.center_ricci_reaction_tendsto hn hdim w hwD hwf hh c⟩

/-- At any cylindrical horizontal limit, the full original scalar-normalized
Ricci ratio converges to one. -/
theorem scalar_frame_ricci_ratio_tendsto_one_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → ProbabilityTheory.Kernel ℝ M) [∀ y, ProbabilityTheory.IsMarkovKernel (κ y)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun y t => κ y t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun y t => κ y t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ η : ℝ, 0 < η ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) η)
    (v : ℕ → ScalarSectionalFrame g f) {D : Matrix (Fin 3) (Fin 3) ℝ}
    (hD : Tendsto (fun n => (v n).matrix) atTop (𝓝 D))
    (hf : Tendsto (fun n => f (v n).center) atTop atTop)
    (hq : Tendsto (fun n => metricScalarAt g (v n).center / f (v n).center) atTop (𝓝 0))
    (hcyl : D ∈ normalizedCylinderSectionalMatrices) :
    Tendsto (fun n => 2 * normSq0S g (v n).center 2 (metricRicciAt g (v n).center) /
      metricScalarAt g (v n).center ^ 2) atTop (𝓝 1) := by
  have h := scalar_frame_ricci_reaction_tendsto_of_zero_avr hn hdim hzero κ
    hcompare hreg hexclude hvol v hD hf hq
  rw [normalizedCylinderSectionalMatrices_reaction_zero hcyl] at h
  have h' := h.add_const 1
  convert h' using 1 <;> simp [mul_div_assoc]

end RicciFlow.VolumeDichotomy
