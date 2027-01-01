/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.UniformMetricReference
import DifferentialGeometry.Geometry.Operator.JetComparison
import DifferentialGeometry.Geometry.Connection.DifferenceJets
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Recurrence

/-! Quantitative smallness of every actual connection-difference jet.
The local frame calculations reuse the pinned DifferenceJets construction;
the homogeneous recurrence retains the small metric-jet factor. -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff BigOperators Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [T2Space M]
  {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
omit [DecidableEq Idx] in
private theorem lowered_component_contraction
    (G g : SmoothRiemannianMetric I M)
    (frame : Idx → (x : M) → TangentSpace I x) {u : Set M}
    (hframe : IsLocalFrameOn I E 1 frame u) (hu : IsOpen u)
    {x : M} (hx : x ∈ u) (idx : Fin 3 → Idx) :
    frameComp0S (metricLoweredConnectionDifferenceField G g) frame x
        (fun i => idx (Equiv.swap (0 : Fin 3) 1 i)) =
      contrTail
        (fun m : Fin 3 → Idx =>
          christoffelSymbolInFrame (leviCivitaConnectionOfMetric g) frame hframe x
              (m 0) (m 1) (m 2) -
            christoffelSymbolInFrame (leviCivitaConnectionOfMetric G) frame hframe x
              (m 0) (m 1) (m 2))
        (frameComp0S (metricTensorField G) frame x) idx := by
  classical
  have hmd := ((hframe.contMDiffOn (idx 1)).contMDiffAt (hu.mem_nhds hx)).mdifferentiableAt
    (show (1 : WithTop ℕ∞) ≠ 0 by simp)
  rw [frameComp0S_apply]
  change G.inner x (PDE.DeTurck.connectionDifference g G x
    (frame (idx (Equiv.swap (0 : Fin 3) 1 0)) x)
    (frame (idx (Equiv.swap (0 : Fin 3) 1 1)) x))
    (frame (idx (Equiv.swap (0 : Fin 3) 1 2)) x) = _
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1)]
  change G.inner x
    ((CovariantDerivative.difference (leviCivitaConnectionOfMetric g)
      (leviCivitaConnectionOfMetric G) x (frame (idx 1) x)) (frame (idx 0) x))
    (frame (idx 2) x) = _
  rw [christoffelSymbolDifference_expansion _ _ frame hframe hx,
    map_sum, sum_apply, contrTail_apply]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [ContinuousLinearMap.map_smul, smul_apply, smul_eq_mul]
  rw [christoffelSymbolDifferenceInFrame_eq_sub _ _ frame hframe
    (idx 0) (idx 1) d hmd]
  change _ * G.inner x (frame d x) (frame (idx 2) x) =
    _ * G.inner x (frame (idx 2) x) (frame d x)
  rw [G.symm]
  rfl

private theorem lowered_tower_norm_le
    (e : Trivialization E (TotalSpace.proj : TotalSpace E (TangentSpace I : M → Type _) → M))
    [MemTrivializationAtlas e]
    (G g : SmoothRiemannianMetric I M) (basis : Module.Basis Idx ℝ E)
    {x : M} (hx : x ∈ e.baseSet)
    (hinv : MetricInverseInBasis G x
      ((e.isLocalFrameOn_localFrame_baseSet I 1 basis).toBasisAt hx)
      (identityInvMetric (Idx := Idx))) (m : ℕ) :
    Real.sqrt (normSq0S G x (3 + m)
      (iterCov G 3 (metricLoweredConnectionDifferenceField G g) m x)) ≤
    compL2 (iterCovCompU (I := I) (fun a y => e.localFrame basis a y)
      (fun y => christoffelSymbolInFrame (leviCivitaConnectionOfMetric G)
        (fun a z => e.localFrame basis a z)
        (e.isLocalFrameOn_localFrame_baseSet I 1 basis) y)
      (akCompField e g G basis) m x) *
    compL2 (frameComp0S (metricTensorField G) (fun a y => e.localFrame basis a y) x) := by
  let frame := fun a y => e.localFrame basis a y
  let hf := e.isLocalFrameOn_localFrame_baseSet I 1 basis
  let chr := fun y => christoffelSymbolInFrame (leviCivitaConnectionOfMetric G) frame hf y
  let F := frameComp0S (metricLoweredConnectionDifferenceField G g) frame
  let B := frameComp0S (metricTensorField G) frame
  let A := akCompField e g G basis
  have hcomp : ∀ y ∈ e.baseSet,
      (fun k : Fin 3 → Idx => F y (fun i => k (Equiv.swap (0 : Fin 3) 1 i))) =
      contrTail (A y) (B y) := by
    intro y hy
    funext k
    exact lowered_component_contraction G g frame hf e.open_baseSet hy k
  have hnorm : Real.sqrt (normSq0S G x (3 + m)
      (iterCov G 3 (metricLoweredConnectionDifferenceField G g) m x)) =
      compL2 (iterCovComp (I := I) frame chr (fun y => contrTail (A y) (B y)) m x) := by
    rw [← compL2_tower_eq G (metricLoweredConnectionDifferenceField G g)
      frame hf e.open_baseSet hx hinv m]
    change compL2 (iterCovComp (I := I) frame chr F m x) = _
    rw [← compL2_iterCovComp_compReindex (Equiv.swap (0 : Fin 3) 1) frame chr F m x,
      iterCovComp_congr_on e.open_baseSet frame chr hcomp m x hx]
  rw [hnorm]
  have hb := compL2_iterCovComp_contrTail_le e.open_baseSet frame chr
    (fun d => frame_e_mdiffOn e basis d)
    (fun d i j => lcChrist_e_mdiffOn e G basis d i j) m A B
    (fun k => akCompField_mdiffOn e g G basis k)
    (fun k => gCompField_mdiffOn e G basis k) hx
  have hzero : ∀ j, compL2 (iterCovComp (I := I) frame chr B (j + 1) x) = 0 := by
    intro j
    rw [compL2_tower_eq G (metricTensorField G) frame hf e.open_baseSet hx hinv (j + 1),
      ← metricCovDerivNorm_eq_iterCov G G (j + 1) (hf.toBasisAt hx) hinv,
      covNorm_self_succ]
  have hsum : (∑ c ∈ Finset.range (m + 1), (m.choose c : ℝ) *
      compL2 (iterCovCompU (I := I) frame chr A c x) *
      compL2 (iterCovComp (I := I) frame chr B (m - c) x)) =
      compL2 (iterCovCompU (I := I) frame chr A m x) * compL2 (B x) := by
    rw [Finset.sum_eq_single m]
    · simp only [Nat.choose_self, Nat.cast_one, one_mul]
      exact congrArg (fun a : ℕ => compL2 (iterCovCompU (I := I) frame chr A m x) *
        compL2 (iterCovComp (I := I) frame chr B a x)) (Nat.sub_self m)
    · intro c hc hcm
      have hpos : 0 < m - c := by
        have hc' := Finset.mem_range.mp hc
        omega
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
      rw [hj, hzero]
      simp
    · intro hm
      exact (hm (Finset.mem_range.mpr (Nat.lt_succ_self m))).elim
  rw [hsum] at hb
  exact hb

omit [DecidableEq Idx] in
private theorem continuousAt_compL2 {X : Type*} [TopologicalSpace X] {r : ℕ}
    {F : X → (Fin r → Idx) → ℝ} {x : X}
    (hF : ∀ k, ContinuousAt (fun y => F y k) x) :
    ContinuousAt (fun y => compL2 (F y)) x := by
  classical
  exact (show ContinuousAt (fun y => ∑ k, (F y k) ^ 2) x from
    tendsto_finsetSum Finset.univ (fun k _ => (hF k).pow 2)).sqrt

omit [CompleteSpace E] [BoundarylessManifold I M] [T2Space M] in
private theorem continuousAt_ginv_compL2
    (e : Trivialization E (TotalSpace.proj : TotalSpace E (TangentSpace I : M → Type _) → M))
    [MemTrivializationAtlas e]
    (g : SmoothRiemannianMetric I M) (basis : Module.Basis Idx ℝ E)
    {x : M} (hx : x ∈ e.baseSet) :
    ContinuousAt (fun y => compL2 (ginvCompField e g basis y)) x := by
  have hmat : ContinuousAt (fun y => gramE e g basis y) x := by
    apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro j
    have h := ((gCompField_mdiffOn e g basis ![i, j]).contMDiffAt
      (e.open_baseSet.mem_nhds hx)).continuousAt
    change ContinuousAt (fun y => g.inner y (e.localFrame basis i y)
      (e.localFrame basis j y)) x at h ⊢
    exact h
  have hinv : ContinuousAt Inv.inv (gramE e g basis x) := by
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (ne_of_gt (gramE_posDef e g basis hx).det_pos)
  have h := hinv.comp hmat
  apply continuousAt_compL2
  intro k
  exact ((continuousAt_pi.mp ((continuousAt_pi.mp h) (k 0))) (k 1))

omit [BoundarylessManifold I M] [DecidableEq Idx] in
private theorem continuousAt_metric_component_jet_norm
    (e : Trivialization E (TotalSpace.proj : TotalSpace E (TangentSpace I : M → Type _) → M))
    [MemTrivializationAtlas e]
    (G g : SmoothRiemannianMetric I M) (basis : Module.Basis Idx ℝ E)
    {x : M} (hx : x ∈ e.baseSet) (j : ℕ) :
    ContinuousAt (fun y => compL2
      (iterCovComp (I := I) (fun a z => e.localFrame basis a z)
        (fun z => christoffelSymbolInFrame (leviCivitaConnectionOfMetric G)
          (fun a z' => e.localFrame basis a z')
          (e.isLocalFrameOn_localFrame_baseSet I 1 basis) z)
        (frameComp0S (metricTensorField g) (fun a z => e.localFrame basis a z)) j y)) x := by
  classical
  apply continuousAt_compL2
  intro k
  exact ((iterCovComp_contMDiffOn e.open_baseSet
    (fun a z => e.localFrame basis a z)
    (fun z => christoffelSymbolInFrame (leviCivitaConnectionOfMetric G)
      (fun a z' => e.localFrame basis a z')
      (e.isLocalFrameOn_localFrame_baseSet I 1 basis) z)
    (frameComp0S (metricTensorField g) (fun a z => e.localFrame basis a z))
    (fun d => frame_e_mdiffOn e basis d)
    (fun d i j' => lcChrist_e_mdiffOn e G basis d i j')
    (fun k' => gCompField_mdiffOn e g basis k') j k).contMDiffAt
    (e.open_baseSet.mem_nhds hx)).continuousAt


omit [BoundarylessManifold I M] in
private theorem component_tower_small_at
    (e : Trivialization E
      (TotalSpace.proj : TotalSpace E (TangentSpace I : M → Type _) → M))
    [MemTrivializationAtlas e]
    (G g : SmoothRiemannianMetric I M) (basis : Module.Basis Idx ℝ E)
    {x : M} (hx : x ∈ e.baseSet) (m : ℕ) (C0 δ : ℝ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hInv : compL2 (ginvCompField e g basis x) ≤ C0)
    (hJet : ∀ a, 1 ≤ a → a ≤ m + 1 →
      compL2 (iterCovComp (I := I) (fun d y => e.localFrame basis d y)
        (fun y => christoffelSymbolInFrame (leviCivitaConnectionOfMetric G)
          (fun d z => e.localFrame basis d z)
          (e.isLocalFrameOn_localFrame_baseSet I 1 basis) y)
        (frameComp0S (metricTensorField g) (fun d y => e.localFrame basis d y)) a x) ≤ δ) :
    compL2 (iterCovCompU (I := I) (fun d y => e.localFrame basis d y)
      (fun y => christoffelSymbolInFrame (leviCivitaConnectionOfMetric G)
        (fun d z => e.localFrame basis d z)
        (e.isLocalFrameOn_localFrame_baseSet I 1 basis) y)
      (akCompField e g G basis) m x) ≤
      inverseContractionRecurrenceConstant (C0+1) (3/2) 2 m * δ := by
  let frame := fun d y => e.localFrame basis d y
  let hf := e.isLocalFrameOn_localFrame_baseSet I 1 basis
  let chr := fun y => christoffelSymbolInFrame (leviCivitaConnectionOfMetric G) frame hf y
  let gc := frameComp0S (metricTensorField g) frame
  let J := fun a y => compL2 (iterCovComp (I := I) frame chr gc a y)
  have heInv : ∀ᶠ y in 𝓝 x, compL2 (ginvCompField e g basis y) ≤ C0+1 := by
    have hc := continuousAt_ginv_compL2 e g basis hx
    exact (hc.eventually (gt_mem_nhds (lt_of_le_of_lt hInv (lt_add_one C0)))).mono
      (fun _ h => h.le)
  have heJet : ∀ a : Fin (m+1), ∀ᶠ y in 𝓝 x, J (a.val+1) y ≤ 2*δ := by
    intro a
    have ha : J (a.val+1) x ≤ δ := hJet _ (by omega) (by omega)
    have hc := continuousAt_metric_component_jet_norm e G g basis hx (a.val+1)
    exact (hc.eventually (gt_mem_nhds (by linarith : J (a.val+1) x < 2*δ))).mono
      (fun _ h => h.le)
  have hN : {y | y ∈ e.baseSet ∧ compL2 (ginvCompField e g basis y) ≤ C0+1 ∧
      ∀ a : Fin (m+1), J (a.val+1) y ≤ 2*δ} ∈ 𝓝 x := by
    filter_upwards [e.open_baseSet.mem_nhds hx,heInv,Filter.eventually_all.mpr heJet]
      with y hy hi hj
    exact ⟨hy,hi,hj⟩
  obtain ⟨V,hVN,hVopen,hxV⟩ := mem_nhds_iff.mp hN
  have hVbase : V ⊆ e.baseSet := fun _ hy => (hVN hy).1
  have hrec := iterated_covariant_contraction_bound_of_koszul hVopen frame chr
    (fun d => (frame_e_mdiffOn e basis d).mono hVbase)
    (fun d i k => (lcChrist_e_mdiffOn e G basis d i k).mono hVbase)
    gc (fun k => (gCompField_mdiffOn e g basis k).mono hVbase)
    (ginvCompField e g basis) (akCompField e g G basis)
    (fun k => (akCompField_mdiffOn e g G basis k).mono hVbase)
    (fun y hy c d => ginv_hinv e g basis (hVbase hy) c d)
    (1/2) (1/2) (-(1/2)) (Equiv.refl (Fin 3))
    (Equiv.swap (0 : Fin 3) 1) ((finRotate 3).symm)
    (fun y hy => koszulComp_at frame hf e.open_baseSet g G (hVbase hy))
    (C0+1) 2 δ (by norm_num) hδ.le hδ1
    (fun _ hy => (hVN hy).2.1) m
    (fun y hy a ha ham => by
      have ha' := (hVN hy).2.2 ⟨a-1,by omega⟩
      simpa only [show a-1+1=a by omega] using ha') x hxV
  norm_num at hrec
  exact hrec

/-- Every connection-difference derivative is linearly small when the positive
metric derivatives are small; the constant is independent of the metrics. -/
theorem exists_connection_difference_jet_small_bound
    (m : ℕ) (ell : ℝ) (hell : 0 < ell) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (G g : SmoothRiemannianMetric I M) (x : M) (δ : ℝ),
      0 < δ → δ ≤ 1 →
      (∀ v : TangentSpace I x, ell * G.inner x v v ≤ g.inner x v v) →
      (∀ a : ℕ, 1 ≤ a → a ≤ m + 1 → metricCovDerivNorm a g G x ≤ δ) →
      Real.sqrt (normSq0S G x (3+m)
        (iterCov G 3 (metricLoweredConnectionDifferenceField G g) m x)) ≤ C*δ := by
  let C := Real.sqrt (Module.finrank ℝ E : ℝ) * inverseContractionRecurrenceConstant
    (Real.sqrt (Module.finrank ℝ E : ℝ)/ell+1) (3/2) 2 m
  have hc : 0 ≤ inverseContractionRecurrenceConstant
      (Real.sqrt (Module.finrank ℝ E : ℝ)/ell+1) (3/2) 2 m :=
    inverse_contraction_recurrence_constant_nonneg (by norm_num) m
  refine ⟨C,mul_nonneg (Real.sqrt_nonneg _) hc,?_⟩
  intro G g x δ hδ hδ1 hLower hJet
  classical
  obtain ⟨basis, hON⟩ := exists_trivONBasis G x
  let e := trivializationAt E (TangentSpace I : M → Type _) x
  let frame := fun d y => e.localFrame basis d y
  let hf := e.isLocalFrameOn_localFrame_baseSet I 1 basis
  let chr := fun y => christoffelSymbolInFrame (leviCivitaConnectionOfMetric G) frame hf y
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x
  have hinv : MetricInverseInBasis G x (hf.toBasisAt hx)
      (identityInvMetric (Idx := Fin (Module.finrank ℝ E))) := by
    apply metricInverseInBasis_identity_of_orthonormal
    intro i j
    simpa only [IsLocalFrameOn.toBasisAt_coe] using hON i j
  have hInv : compL2 (ginvCompField e g basis x) ≤
      Real.sqrt (Module.finrank ℝ E : ℝ) / ell := by
    have hi := ginv_compL2_le e g basis ell hell (fun v => by
      rw [gramE_dotVec]
      have h := hLower (∑ i, v i • e.localFrame basis i x)
      have hG : G.inner x (∑ i, v i • e.localFrame basis i x)
          (∑ i, v i • e.localFrame basis i x) = v ⬝ᵥ v := by
        rw [← gramE_dotVec, gramE_eq_one e G basis hON, Matrix.one_mulVec]
      rwa [hG] at h)
    simpa only [Fintype.card_fin] using hi
  have hcompJet : ∀ a, 1 ≤ a → a ≤ m + 1 →
      compL2 (iterCovComp (I := I) frame chr (frameComp0S (metricTensorField g) frame)
        a x) ≤ δ := by
    intro a ha ham
    rw [compL2_tower_eq G (metricTensorField g) frame hf e.open_baseSet hx hinv a,
      ← metricCovDerivNorm_eq_iterCov g G a (hf.toBasisAt hx) hinv]
    exact hJet a ha ham
  have hA := component_tower_small_at e G g basis hx m
    (Real.sqrt (Module.finrank ℝ E : ℝ)/ell) δ hδ hδ1 hInv hcompJet
  have hGbase : compL2 (frameComp0S (metricTensorField G) frame x) ≤
      Real.sqrt (Module.finrank ℝ E : ℝ) := by
    have h := covNorm0_le G G x (C := 1) le_rfl (fun v => by simp)
    rw [one_mul] at h
    have h0 := compL2_tower_eq G (metricTensorField G) frame hf e.open_baseSet hx hinv 0
    have hn := metricCovDerivNorm_eq_iterCov G G 0 (hf.toBasisAt hx) hinv
    rw [← h0] at hn
    exact hn ▸ h
  have hL := lowered_tower_norm_le e G g basis hx hinv m
  have hp := mul_le_mul hA hGbase (compL2_nonneg _) (mul_nonneg hc hδ.le)
  exact (hL.trans hp).trans_eq (by dsimp [C]; ring)

/-- Actual connection-difference jets tend uniformly to zero on compact
cylinders, using the original fixed-reference metric convergence. -/
theorem eventually_connection_difference_jet_lt [I.Boundaryless]
    (R : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    (G : ℕ → ℝ → SmoothRiemannianMetric I M) {a b : ℝ} (hab : a ≤ b)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2,(g z.1).inner z.2⟩ : Bundle.TotalSpace
        (E →L[ℝ] E →L[ℝ] ℝ) (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Icc a b ×ˢ univ))
    {C : Set M} (hC : IsCompact C) (p : ℕ)
    (hconv : ∀ η : ℝ, 0 < η → ∀ᶠ j in atTop, ∀ t ∈ Icc a b,
      metricDerivNormSupOn C (p+1) (G j t) (g t) R < η)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ t ∈ Icc a b, ∀ x ∈ C,
      Real.sqrt (normSq0S (g t) x (3+p)
        (iterCov (g t) 3 (metricLoweredConnectionDifferenceField (g t) (G j t)) p x)) < ε := by
  obtain ⟨A,hA,hbound⟩ := exists_connection_difference_jet_small_bound
    (I := I) (M := M) p (1/2) (by norm_num)
  let δ := min (1/2) (ε/(A+1))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hbudget : A*δ < ε := by
    have h := (le_div_iff₀ (by positivity : 0 < A+1)).mp
      (min_le_right (1/2) (ε/(A+1)))
    change δ*(A+1) ≤ ε at h
    nlinarith
  filter_upwards [eventually_relative_metric_jets_lt R g G hab hg hC (p+1) hconv hδ] with j hj
  intro t ht x hx
  have heq := metricUniformEquivalentOn_of_metricDerivNorm_le_half C (g t) (G j t)
    (fun y hy => (hj t ht y hy 0 (by omega)).le.trans (min_le_left _ _))
  have hcov (r : ℕ) (hr : 1 ≤ r) (hrp : r ≤ p+1) :
      metricCovDerivNorm r (G j t) (g t) x ≤ δ := by
    have hh := covNorm_le_add r (G j t) (g t) (g t) x
    obtain ⟨r',rfl⟩ : ∃ r', r = r'+1 := ⟨r-1,by omega⟩
    rw [covNorm_self_succ,zero_add] at hh
    exact hh.trans (hj t ht x hx _ hrp).le
  have hb := hbound (g t) (G j t) x δ hδ
    ((min_le_left _ _).trans (by norm_num))
    (fun v => by simpa using (heq.2 x hx v).1) hcov
  exact hb.trans_lt hbudget

end RicciFlow.VolumeDichotomy
