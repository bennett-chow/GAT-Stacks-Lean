/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalWeightedPhysicalBound
import RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalQuotientEnergyCoherence

/-! # Global canonical endpoint mass with local gradient action -/
noncomputable section
open DifferentialGeometry.Geometry.Operator
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

set_option maxHeartbeats 600000 in
-- Elaborate the actual original row and global-field dependent contract.
/-- The fixed global weighted mass and each compact gradient action share one source budget. -/
def nativeCanonicalGlobalMassActionContract
    (S : SolutionOn (I := I) (M := M) D) (k : ℝ → C^∞⟮I, M; ℝ⟯)
    {c T : ℝ} (hT : 0 < T)
    (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT)
    (hW : nativeCanonicalWeightedL2Contract S k hT ht) : Prop :=
  let q := S.family.metric c
  let O := {V : TopologicalSpace.Opens M // IsCompact (closure (V : Set M))}
  let : ∀ V : O, SigmaCompactSpace V.val := fun V => isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I V.val.isOpen)
  let Test := {Z : (∀ x : M, TangentSpace I x) //
    @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)) ∧
    ∀ᵐ x ∂riemannianVolumeMeasure I M q, q.inner x (Z x) (Z x) ≤ 1}
  let pt := projIcc 0 T hT.le
  let pr := fun r : ℝ => (⟨c - pt r, sub_le_sub_left (pt r).2.2 c,
    sub_le_self c (pt r).2.1⟩ : Icc (c - T) c)
  let hc : nativeCanonicalVectorRowLimitContract (c := c) S k hT := ht.choose.choose
    ∀ (V : O) (χ : M → ℝ) (_hχ : ContMDiff I 𝓘(ℝ) ∞ χ)
      (_hcomp : HasCompactSupport χ) (_hsupp : tsupport χ ⊆ (V.val : Set M)),
      let qV := q.restrictOpen V.val
      let ψ := fun (t : Icc (0 : ℝ) T) (x : V.val) => χ x / k (c - t) x
      ∃ A : ℝ, ∃ hA : 0 ≤ A,
        ∃ hs : ∀ t, ContMDiff I 𝓘(ℝ) ∞ (ψ t),
        ∃ ha : ∀ t x, |ψ t x| ≤ A,
        ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ Z : Test,
          ∃! Y : timeL2 (TensorH1Compl qV 1 0) T,
            ((fun r => TensorH1ComplToTensorL2 qV 1 0 (Y r)) =ᵐ[timeMeasure T]
              fun r => vectorL2Mul qV (ψ (pt r)) (hs (pt r)) A hA (ha (pt r))
                (hc.choose V Z (pt r))) ∧ ‖Y‖ ^ 2 ≤ M₀ ∧
              ∀ (θ : M → ℝ) (hθ : ContMDiff I 𝓘(ℝ) ∞ θ),
                (∀ x, 0 ≤ θ x) → (∀ x, θ x ≤ 1) →
                (∀ x ∈ tsupport θ, ∀ᶠ y in 𝓝 x, χ y = 1) →
                ∃ FV : NativeSlabEvolution (c := c) (solutionOnRestrictOpen S V.val) hT,
                  ∃ Aφ : ℝ, ∃ hAφ : 0 ≤ Aφ,
                    ∃ haφ : ∀ r ∈ Icc (c - T) c, ∀ x, |θ x * k r x| ≤ Aφ,
                    let g := fun r => (S.family.metric r).restrictOpen V.val
                    let w := fun r (x : V.val) => θ x * k r x
                    let hw := fun r (_hr : r ∈ Icc (c - T) c) =>
                      (hθ.mul (k r).contMDiff).comp contMDiff_subtype_val
                    let B := vectorMetricFamilyWeightedEnergy qV g FV.metricBound
                      FV.connectionBound w hw Aφ hAφ (fun r hr x => haφ r hr x)
                    let mass := fun t : Icc (0 : ℝ) T => ‖(hW Z t).choose‖ ^ 2
                    Integrable (fun r => B (pr r) (Y r) (Y r)) (timeMeasure T) ∧
                      ∀ t : Icc (0 : ℝ) T,
                        0 ≤ mass t ∧
                        0 ≤ (∫ r in (0 : ℝ)..(t : ℝ), B (pr r) (Y r) (Y r)) ∧
                        mass t + 2 * (∫ r in (0 : ℝ)..(t : ℝ), B (pr r) (Y r) (Y r)) ≤
                          ∫ x, k c x * q.inner x (Z.val x) (Z.val x)
                            ∂riemannianVolumeMeasure I M q

open DifferentialGeometry.TensorMetric in
omit [I.Boundaryless] in
private lemma tensor_weight_mono (g : SmoothRiemannianMetric I M)
    (f p : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hp : ContMDiff I 𝓘(ℝ) ∞ p)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ x, |f x| ≤ A) (hb : ∀ x, |p x| ≤ B) (he : ∀ x, f x ≤ p x)
    (v : TensorL2 1 1 g) :
    ⟪tensor11L2Mul g f hf A hA ha v, v⟫_ℝ ≤
      ⟪tensor11L2Mul g p hp B hB hb v, v⟫_ℝ := by
  refine UniformSpace.Completion.induction_on v (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro S
  rw [tensor11L2Mul_core, tensor11L2Mul_core, UniformSpace.Completion.inner_coe,
    UniformSpace.Completion.inner_coe, SmoothCcTensor.inner_def, SmoothCcTensor.inner_def]
  apply integral_mono (SmoothCcTensor.integrable_inner_cross _ S)
    (SmoothCcTensor.integrable_inner_cross _ S)
  intro x
  change tensorInnerPointwise g 1 1 x ((scalarSmul g 1 1 ⟨f, hf⟩ S).toFun x) (S.toFun x) ≤
    tensorInnerPointwise g 1 1 x ((scalarSmul g 1 1 ⟨p, hp⟩ S).toFun x) (S.toFun x)
  have hsf : (scalarSmul g 1 1 ⟨f, hf⟩ S).toFun x = f x • S.toFun x :=
    scalarSmul_toFun_apply g 1 1 ⟨f, hf⟩ S x
  have hsp : (scalarSmul g 1 1 ⟨p, hp⟩ S).toFun x = p x • S.toFun x :=
    scalarSmul_toFun_apply g 1 1 ⟨p, hp⟩ S x
  rw [hsf, hsp, tensorInnerPointwise_smul_left, tensorInnerPointwise_smul_left]
  exact mul_le_mul_of_nonneg_right (he x) (tensorInnerPointwise_nonneg g 1 1 x (S.toFun x))

open private inner_core from RicciFlow.Analysis.Integration.L2.VectorOpenExtension in
omit [I.Boundaryless] in
private lemma composed_mass_identity (g : SmoothRiemannianMetric I M)
    (f a p w : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (ha : ContMDiff I 𝓘(ℝ) ∞ a)
    (hp : ContMDiff I 𝓘(ℝ) ∞ p) (hw : ContMDiff I 𝓘(ℝ) ∞ w)
    (A B C D : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hfa : ∀ x, |f x| ≤ A) (hab : ∀ x, |a x| ≤ B)
    (hpc : ∀ x, |p x| ≤ C) (hwd : ∀ x, |w x| ≤ D)
    (he : ∀ x, (f x * a x) * (f x * a x) = w x * (p x * p x))
    (v : TensorL2 1 0 g) :
    ‖vectorL2Mul g f hf A hA hfa (vectorL2Mul g a ha B hB hab v)‖ ^ 2 =
      ⟪vectorL2Mul g w hw D hD hwd (vectorL2Mul g p hp C hC hpc v),
        vectorL2Mul g p hp C hC hpc v⟫_ℝ := by
  refine (denseRange_compactTangentTensorL2 g).induction_on v
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro X
  rw [← real_inner_self_eq_norm_sq]
  simp only [vectorL2Mul_core, inner_core]
  apply integral_congr_ae
  filter_upwards [] with x
  change g.inner x (f x • (a x • X.val x)) (f x • (a x • X.val x)) =
    g.inner x (w x • (p x • X.val x)) (p x • X.val x)
  simp only [map_smul, smul_apply, smul_eq_mul]
  linear_combination (g.inner x (X.val x) (X.val x)) * he x

open private window_integral from
  RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalQuotientSourceBudget in
private lemma window_mono {T : ℝ} (t : Icc (0 : ℝ) T) (f p : ℝ → ℝ)
    (hf : Integrable f (timeMeasure T)) (hp : Integrable p (timeMeasure T))
    (he : f ≤ᵐ[timeMeasure T] p) :
    (∫ r in (0 : ℝ)..(t : ℝ), f r) ≤ ∫ r in (0 : ℝ)..(t : ℝ), p r := by
  classical
  rw [← window_integral t f, ← window_integral t p]
  have hind (v : ℝ → ℝ) :
      (fun r => if r ∈ Ioc (0 : ℝ) (t : ℝ) then v r else 0) =
        (Ioc (0 : ℝ) (t : ℝ)).indicator v := by
    ext r
    by_cases h : r ∈ Ioc (0 : ℝ) (t : ℝ) <;> simp [h]
  rw [hind f, hind p]
  apply integral_mono_ae (hf.indicator measurableSet_Ioc) (hp.indicator measurableSet_Ioc)
  filter_upwards [he] with r hr
  by_cases h : r ∈ Ioc (0 : ℝ) (t : ℝ) <;> simp [h, hr]

set_option maxHeartbeats 4800000 in
-- Compare actual compact energies and pass the same global weighted field to the limit.
open private supported_multiplier_extension from
  RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalQuotientGluing in
open private sqrt_weight_algebra from
  RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalWeightedL2 in
open private multiplier_metric from
  RicciFlow.Geometry.Flow.RicciFlow.NativeSharpLocalQuotientMass in
open private supported_cutoff_limit from RicciFlow.Analysis.Integration.L2.VectorOpenL2Support in
/-- Global canonical mass and each compact gradient action retain one original source budget. -/
theorem native_canonical_global_mass_action
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (k : ℝ → C^∞⟮I, M; ℝ⟯)
    (hk : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    (hpos : ∀ t ∈ D.regular, ∀ x, 0 < k t x)
    (hheat : ∀ t ∈ D.regular, ∀ x,
      HasDerivAt (fun r => k r x)
        (-ΔG (S.family.metric t) (k t) x + metricScalarAt (S.family.metric t) x * k t x) t)
    {c T : ℝ} (hT : 0 < T) (hKD : Icc (c - T) c ⊆ D.regular)
    (hki : Integrable (k c) (riemannianVolumeMeasure I M (S.family.metric c)))
    (hkm : (∫ x, k c x ∂riemannianVolumeMeasure I M (S.family.metric c)) ≤ 1)
    (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT)
    (hW : nativeCanonicalWeightedL2Contract S k hT ht) :
    nativeCanonicalGlobalMassActionContract S k hT ht hW := by
  classical
  have hBudget := native_canonical_quotient_source_budget S hS k hk hpos hheat hT hKD hki hkm ht
  have hCo := native_canonical_quotient_energy_coherence S hS k hk hpos hheat hT hKD
    ht.choose.choose
  unfold nativeCanonicalGlobalMassActionContract
  intro q O _σO Test pt pr hc V χ hχ hcomp hsupp qV ψ
  obtain ⟨A, hA, hs, ha, M₀, hM₀, hY⟩ := hBudget V χ hχ hcomp hsupp
  refine ⟨A, hA, hs, ha, M₀, hM₀, ?_⟩
  intro Z
  let Y : timeL2 (TensorH1Compl qV 1 0) T := (hY Z).choose
  have hy := (hY Z).choose_spec.1
  refine ⟨Y, ⟨hy.1, hy.2.1, ?_⟩, ?_⟩
  · intro θ hθ hnθ hlθ hnear
    have hd := hy.2.2 θ hθ hnθ hlθ hnear
    let FV := hd.choose
    let C := hd.choose_spec.choose
    have hC := hd.choose_spec.choose_spec.choose
    have hcw := hd.choose_spec.choose_spec.choose_spec.choose
    have hi := hd.choose_spec.choose_spec.choose_spec.choose_spec.1
    have hclock := hd.choose_spec.choose_spec.choose_spec.choose_spec.2
    refine ⟨FV, C, hC, hcw, hi, ?_⟩
    intro t
    refine ⟨sq_nonneg _, (hclock t).2.1, ?_⟩
    let g := S.family.metric (c - t)
    let W := (hW Z t).choose
    let w := fun r (x : V.val) => θ x * k r x
    let hw := fun r (_hr : r ∈ Icc (c - T) c) =>
      (hθ.mul (k r).contMDiff).comp (contMDiff_subtype_val (U := V.val))
    let B := vectorMetricFamilyWeightedEnergy qV
      (fun r => (S.family.metric r).restrictOpen V.val) FV.metricBound
      FV.connectionBound w hw C hC (fun r hr x => hcw r hr x)
    let e := fun r => B (pr r) (Y r) (Y r)
    let J := ∫ r in (0 : ℝ)..(t : ℝ), e r
    let L := ∫ x, k c x * q.inner x (Z.val x) (Z.val x) ∂riemannianVolumeMeasure I M q
    change ‖W‖ ^ 2 + 2 * J ≤ L
    have hp : ∀ x, 0 < k (c - t) x := hpos (c - t)
      (hKD ⟨sub_le_sub_left t.property.2 c, sub_le_self c t.property.1⟩)
    let : LocallyCompactSpace H := I.locallyCompactSpace
    let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
    let K := CompactExhaustion.choice M
    obtain ⟨N, hN⟩ := K.exists_superset_of_isCompact V.property
    have hθK : tsupport θ ⊆ K N := by
      intro x hx
      apply hN
      apply subset_closure
      apply hsupp
      apply subset_tsupport χ
      change χ x ≠ 0
      rw [(hnear x hx).self_of_nhds]
      exact one_ne_zero
    have hcut (n : ℕ) := DifferentialGeometry.Topology.exists_contMDiff_cutoff_of_isCompact
      (I := I) (K.isCompact (n + N)) isOpen_interior (K.subset_interior_succ (n + N))
    choose η hη hcη hsη heη hηone using hcut
    let U : ℕ → O := fun n => ⟨⟨interior (K (n + N + 2)), isOpen_interior⟩,
      (K.isCompact (n + N + 2)).of_isClosed_subset isClosed_closure
        (closure_minimal interior_subset (K.isCompact (n + N + 2)).isClosed)⟩
    have hbη (n : ℕ) (x : M) : |η n x| ≤ 1 := by
      rw [abs_of_nonneg (heη n x).1]
      exact (heη n x).2
    let P := fun n => vectorL2Mul g (η n) (hη n) 1 zero_le_one (hbη n)
    have hsχ (n : ℕ) : tsupport (η (n + 1)) ⊆ ((U n).val : Set M) := by
      change tsupport (η (n + 1)) ⊆ interior (K (n + N + 2))
      convert hsη (n + 1) using 1
      congr 2
      omega
    have hsηU (n : ℕ) : tsupport (η n) ⊆ ((U n).val : Set M) :=
      (hsη n).trans (interior_mono (K.subset (by omega : n + N + 1 ≤ n + N + 2)))
    have hηθ (n : ℕ) (x : M) (hx : x ∈ tsupport θ) :
        ∀ᶠ y in 𝓝 x, η n y = 1 :=
      (eventually_nhdsSet_iff_forall.mp (hηone n)) x
        (K.subset (by omega : N ≤ n + N) (hθK hx))
    have hbound (n : ℕ) : ‖P n W‖ ^ 2 + 2 * J ≤ L := by
      obtain ⟨A', hA', hs', ha', M', _hM', hY'⟩ :=
        hBudget (U n) (η (n + 1)) (hη (n + 1)) (hcη (n + 1)) (hsχ n)
      let Y' := (hY' Z).choose
      have hy' := (hY' Z).choose_spec.1
      let θn := fun x => η n x * η n x
      have hθn := (hη n).mul (hη n)
      have hnθn (x : M) : 0 ≤ θn x := mul_self_nonneg _
      have hlθn (x : M) : θn x ≤ 1 := by
        dsimp only [θn]
        nlinarith only [(heη n x).1, (heη n x).2]
      have hnη (x : M) (hx : x ∈ tsupport (η n)) :
          ∀ᶠ y in 𝓝 x, η (n + 1) y = 1 := by
        apply (eventually_nhdsSet_iff_forall.mp (hηone (n + 1))) x
        simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
          interior_subset (hsη n hx)
      have hnearθn (x : M) (hx : x ∈ tsupport θn) :
          ∀ᶠ y in 𝓝 x, η (n + 1) y = 1 := hnη x (tsupport_mul_subset_left hx)
      have hdn := hy'.2.2 θn hθn hnθn hlθn hnearθn
      let Fn := hdn.choose
      let Cn := hdn.choose_spec.choose
      have hCn := hdn.choose_spec.choose_spec.choose
      have hcn := hdn.choose_spec.choose_spec.choose_spec.choose
      have hin := hdn.choose_spec.choose_spec.choose_spec.choose_spec.1
      have hclockn := hdn.choose_spec.choose_spec.choose_spec.choose_spec.2
      let qn := q.restrictOpen (U n).val
      let gn := fun r => (S.family.metric r).restrictOpen (U n).val
      let wn := fun r (x : (U n).val) => θn x * k r x
      let hwn := fun r (_hr : r ∈ Icc (c - T) c) =>
        (hθn.mul (k r).contMDiff).comp (contMDiff_subtype_val (U := (U n).val))
      let Bn := vectorMetricFamilyWeightedEnergy qn gn Fn.metricBound Fn.connectionBound
        wn hwn Cn hCn (fun r hr x => hcn r hr x)
      let en := fun r => Bn (pr r) (Y' r) (Y' r)
      have hco := (hCo V (U n) χ (η (n + 1)) hχ (hη (n + 1))
        hcomp (hcη (n + 1)) hsupp (hsχ n) Z A A' hA hA' hs hs' ha ha'
        Y Y' hy.1 hy'.1 FV Fn θ hθ hnear (hηθ (n + 1)) C C hC hC hcw hcw).1
      have horder (x : M) : θ x ≤ θn x := by
        by_cases hx : x ∈ tsupport θ
        · have hone := (hηθ n x hx).self_of_nhds
          simpa only [θn, hone, one_mul] using hlθ x
        · rw [image_eq_zero_of_notMem_tsupport hx]
          exact hnθn x
      have hJ : J ≤ ∫ r in (0 : ℝ)..(t : ℝ), en r := by
        apply window_mono t e en hi hin
        filter_upwards [hco] with r hr
        change e r = _ at hr
        rw [hr]
        exact tensor_weight_mono (gn (pr r)) _ _ _ _ C Cn hC hCn
          (fun x => hcw (pr r) (pr r).property x)
          (fun x => hcn (pr r) (pr r).property x)
          (fun x => mul_le_mul_of_nonneg_right (horder x)
            (hpos (pr r) (hKD (pr r).property) x).le) _
      let Ft := vectorL2MetricEquiv qn (gn (c - t))
        (Fn.metricBound (c - t)
          ⟨sub_le_sub_left t.property.2 c, sub_le_self c t.property.1⟩)
      let u := Ft (hc.choose (U n) Z t)
      let p := fun x : (U n).val => η (n + 1) x / k (c - t) x
      let v := Ft (vectorL2Mul qn p (hs' t) A' hA' (ha' t) (hc.choose (U n) Z t))
      let mass := ⟪vectorL2Mul (gn (c - t)) (wn (c - t))
        (hwn (c - t) ⟨sub_le_sub_left t.property.2 c, sub_le_self c t.property.1⟩)
        Cn hCn (fun x => hcn (c - t)
          ⟨sub_le_sub_left t.property.2 c, sub_le_self c t.property.1⟩ x) v, v⟫_ℝ
      have hmass : ‖P n W‖ ^ 2 = mass := by
        have hiData := (hW Z t).choose_spec.1.2 (U n)
        let Ai := hiData.choose
        have hAi := hiData.choose_spec.choose
        have hi := hiData.choose_spec.choose_spec.choose
        have hai := hiData.choose_spec.choose_spec.choose_spec.choose
        have hRi := hiData.choose_spec.choose_spec.choose_spec.choose_spec
        let a := fun x : (U n).val => (Real.sqrt (k (c - t) (x : M)))⁻¹
        let Ext := (exists_unique_native_vector_open_extension g (U n).val).choose
        let R := (exists_unique_native_vector_open_L2_restriction g (U n).val).choose
        have hRW : R W = vectorL2Mul (gn (c - t)) a hi Ai hAi hai u := hRi Fn
        have hext := supported_multiplier_extension g (U n).val (η n) (hη n)
          1 zero_le_one (hbη n) (hsηU n) W
        have halg (x : (U n).val) :
            (η n x * a x) * (η n x * a x) = wn (c - t) x * (p x * p x) := by
          have he : η n (x : M) * η (n + 1) x = η n x := by
            by_cases hx : (x : M) ∈ tsupport (η n)
            · rw [(hnη x hx).self_of_nhds, mul_one]
            · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
          simpa only [a, p, wn, θn, div_eq_mul_inv] using
            sqrt_weight_algebra (η n x) (η (n + 1) x) (k (c - t) x) (hp x) he
        have he := composed_mass_identity (gn (c - t)) (fun x : (U n).val => η n x)
          a p (wn (c - t)) ((hη n).comp contMDiff_subtype_val) hi (hs' t)
          (hwn (c - t) ⟨sub_le_sub_left t.property.2 c, sub_le_self c t.property.1⟩)
          1 Ai A' Cn zero_le_one hAi hA' hCn (fun x => hbη n x) hai (ha' t)
          (fun x => hcn (c - t)
            ⟨sub_le_sub_left t.property.2 c, sub_le_self c t.property.1⟩ x) halg u
        have hm := multiplier_metric qn (gn (c - t))
          (Fn.metricBound (c - t)
            ⟨sub_le_sub_left t.property.2 c, sub_le_self c t.property.1⟩)
          p (hs' t) A' hA' (ha' t) (hc.choose (U n) Z t)
        change v = _ at hm
        rw [← hm] at he
        calc
          ‖P n W‖ ^ 2 = ‖Ext (vectorL2Mul (gn (c - t))
              (fun x : (U n).val => η n x) ((hη n).comp contMDiff_subtype_val)
              1 zero_le_one (fun x => hbη n x) (R W))‖ ^ 2 := by rw [hext]
          _ = _ := by rw [Ext.norm_map, hRW]; exact he
      have hbn : mass + 2 * (∫ r in (0 : ℝ)..(t : ℝ), en r) ≤ L := (hclockn t).2.2
      rw [hmass]
      linarith only [hJ, hbn]
    let Norm := (VectorPhysicalNorm.exists_unique_physical_vector_norm g).choose
    have hNorm := (VectorPhysicalNorm.exists_unique_physical_vector_norm g).choose_spec.1
    have hlim : Tendsto (fun n => P n W) atTop (𝓝 W) := by
      apply supported_cutoff_limit g ⊤ Norm hNorm.1 hNorm.2.1 W
        (Eventually.of_forall fun x hx => (hx (by trivial)).elim)
        (fun n => ⟨η n, hη n⟩) heη
      intro x _hx
      obtain ⟨m, hm⟩ := K.exists_mem x
      filter_upwards [eventually_ge_atTop m] with n hn
      exact ((eventually_nhdsSet_iff_forall.mp (hηone n)) x
        (K.subset (by omega : m ≤ n + N) hm)).self_of_nhds
    exact le_of_tendsto ((hlim.norm.pow 2).add tendsto_const_nhds)
      (Eventually.of_forall hbound)
  · intro Y' hy'
    apply Lp.ext
    filter_upwards [hy'.1, hy.1] with r hr hr'
    exact vectorH1ToTensorL2_injective qV (hr.trans hr'.symm)

end DifferentialGeometry.PDE.RicciFlow
end
