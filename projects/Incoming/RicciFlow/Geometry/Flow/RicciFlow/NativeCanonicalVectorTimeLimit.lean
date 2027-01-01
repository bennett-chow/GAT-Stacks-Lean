/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalVectorPhysicalBound

/-! # Local time-L2 convergence of canonical vector densities -/
noncomputable section
open DifferentialGeometry.Geometry.Operator
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace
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
-- The contract unfolds the two nested native canonical existence witnesses.
/-- The actual canonical vector density is locally Bochner L2 in time, and every
original exhaustion converges to that same density in the time-L2 norm. -/
def nativeCanonicalVectorTimeLimitContract
    (S : SolutionOn (I := I) (M := M) D) (k : ℝ → C^∞⟮I, M; ℝ⟯)
    {c T : ℝ} (hT : 0 < T) : Prop :=
  let q := S.family.metric c
  let O := {A : TopologicalSpace.Opens M // IsCompact (closure (A : Set M))}
  let : ∀ A : O, SigmaCompactSpace A.val := fun A => isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I A.val.isOpen)
  let Test := {Z : (∀ x : M, TangentSpace I x) //
    @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)) ∧
    ∀ᵐ x ∂riemannianVolumeMeasure I M q, q.inner x (Z x) (Z x) ≤ 1}
  let pt := projIcc 0 T hT.le
  ∃ hp : nativeCanonicalVectorPhysicalBoundContract (c := c) S k hT,
    let hc : nativeCanonicalVectorRowLimitContract (c := c) S k hT := hp.choose
    ∀ (A : O) (Z : Test),
    ∃ w : timeL2 (TensorL2 1 0 (q.restrictOpen A.val)) T,
      (w =ᵐ[timeMeasure T] fun r => hc.choose A Z (pt r)) ∧
      ∀ (U : ℕ → TopologicalSpace.Opens M)
        (_hU : ∀ n, IsCompact (closure (U n : Set M))) (_hmono : Monotone U)
        (_hcover : (⋃ n, (U n : Set M)) = univ),
      let : ∀ n, SigmaCompactSpace (U n) := fun n => isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen I (U n).isOpen)
      ∀ (F : ∀ n, NativeSlabEvolution (c := c) (solutionOnRestrictOpen S (U n)) hT)
        (b : ∀ n, Lp ℝ 2 (riemannianVolumeMeasure I (U n) (q.restrictOpen (U n))))
        (_hb : ∀ n, b n =ᵐ[riemannianVolumeMeasure I (U n) (q.restrictOpen (U n))]
          (fun x : U n => k c (x : M))),
      let R := (exists_unique_native_vector_open_L2_restriction q A.val).choose
      let L := fun n => (exists_unique_native_vector_open_extension q (U n)).choose
      let Mult := fun n => (exists_unique_native_source_open_extension q (U n)
        Z.val Z.property.1 Z.property.2).choose_spec.1.2.choose
      ∃ v : ℕ → timeL2 (TensorL2 1 0 (q.restrictOpen A.val)) T,
        (∀ n, v n =ᵐ[timeMeasure T]
          fun r => R (L n ((F n).vectorL2 (Mult n (b n)) (pt r)))) ∧
        Tendsto v atTop (𝓝 w)

private lemma time_l2_of_bounded_limit
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {T : ℝ} (hT : 0 < T) (f : ℕ → C(Icc (0 : ℝ) T, X))
    (w : Icc (0 : ℝ) T → X)
    (hlim : ∀ t, Tendsto (fun n => f n t) atTop (𝓝 (w t)))
    (N : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hbound : ∀ n, N ≤ n → ∀ t, ‖f n t‖ ≤ B) :
    let pt := projIcc 0 T hT.le
    ∃ W : timeL2 X T,
      (W =ᵐ[timeMeasure T] fun r => w (pt r)) ∧
      ∃ v : ℕ → timeL2 X T,
        (∀ n, v n =ᵐ[timeMeasure T] fun r => f n (pt r)) ∧
        Tendsto v atTop (𝓝 W) := by
  intro pt
  have hm (n : ℕ) : MemLp (fun r => f n (pt r)) 2 (timeMeasure T) :=
    MemLp.of_bound ((f n).continuous.comp continuous_projIcc).aestronglyMeasurable
      ‖f n‖ (Eventually.of_forall fun r => (f n).norm_coe_le_norm (pt r))
  have hwm : AEStronglyMeasurable (fun r => w (pt r)) (timeMeasure T) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hm n).aestronglyMeasurable)
      (Eventually.of_forall fun r => hlim (pt r))
  have hwb (t : Icc (0 : ℝ) T) : ‖w t‖ ≤ B :=
    le_of_tendsto (hlim t).norm (eventually_atTop.2 ⟨N, fun n hn => hbound n hn t⟩)
  have hwL : MemLp (fun r => w (pt r)) 2 (timeMeasure T) :=
    MemLp.of_bound hwm B (Eventually.of_forall fun r => hwb (pt r))
  let W := hwL.toLp (fun r => w (pt r))
  let v := fun n => (hm n).toLp (fun r => f n (pt r))
  have he (n : ℕ) : ‖v (n + N) - W‖ ^ 2 =
      ∫ r, ‖f (n + N) (pt r) - w (pt r)‖ ^ 2 ∂timeMeasure T := by
    rw [DifferentialGeometry.Analysis.Parabolic.TimeSobolev.norm_sq_eq_integral]
    change (∫ r, ‖(v (n + N) - W) r‖ ^ 2 ∂timeMeasure T) = _
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (v (n + N)) W, (hm (n + N)).coeFn_toLp,
      hwL.coeFn_toLp] with r hr hf hw
    rw [hr, Pi.sub_apply, hf, hw]
  have hD : Tendsto (fun n => ∫ r, ‖f (n + N) (pt r) - w (pt r)‖ ^ 2 ∂timeMeasure T)
      atTop (𝓝 0) := by
    have hd := tendsto_integral_of_dominated_convergence (μ := timeMeasure T)
      (f := fun _ => (0 : ℝ))
      (F := fun n r => ‖f (n + N) (pt r) - w (pt r)‖ ^ 2) (fun _ => (2 * B) ^ 2)
      (fun n => ((hm (n + N)).aestronglyMeasurable.sub hwm).norm.pow 2)
      (integrable_const ((2 * B) ^ 2))
    have hd0 : Tendsto (fun n => ∫ r, ‖f (n + N) (pt r) - w (pt r)‖ ^ 2 ∂timeMeasure T)
        atTop (𝓝 (∫ _r, (0 : ℝ) ∂timeMeasure T)) := by
      apply hd
      · intro n
        filter_upwards [] with r
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have h := (norm_sub_le (f (n + N) (pt r)) (w (pt r))).trans
          (add_le_add (hbound (n + N) (Nat.le_add_left N n) (pt r)) (hwb (pt r)))
        nlinarith [norm_nonneg (f (n + N) (pt r) - w (pt r))]
      · filter_upwards [] with r
        have hl := (tendsto_add_atTop_iff_nat N).2 (hlim (pt r))
        simpa only [sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
          ((hl.sub (tendsto_const_nhds (x := w (pt r)))).norm.pow 2)
    simpa only [integral_zero] using hd0
  have hn := Real.continuous_sqrt.continuousAt.tendsto.comp hD
  change Tendsto (fun n => Real.sqrt (∫ r, ‖f (n + N) (pt r) - w (pt r)‖ ^ 2
    ∂timeMeasure T)) atTop (𝓝 (Real.sqrt 0)) at hn
  simp only [← he, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] at hn
  exact ⟨W, hwL.coeFn_toLp, v, fun n => (hm n).coeFn_toLp,
    (tendsto_add_atTop_iff_nat N).1 (tendsto_iff_norm_sub_tendsto_zero.mpr hn)⟩

private lemma bounded_tail_of_difference
    {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {T : ℝ} (f : ℕ → C(Icc (0 : ℝ) T, X)) (s : ℕ → Icc (0 : ℝ) T → Y)
    (N : ℕ) (C R : ℝ) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hs : ∀ n t, ‖s n t‖ ≤ R)
    (hd : ∀ t n m, N ≤ n → N ≤ m → ‖f m t - f n t‖ ≤ C * ‖s m t - s n t‖) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n, N ≤ n → ∀ t, ‖f n t‖ ≤ B := by
  refine ⟨‖f N‖ + C * (2 * R), by positivity, ?_⟩
  intro n hn t
  have hs' : ‖s n t - s N t‖ ≤ 2 * R :=
    (norm_sub_le _ _).trans (by linarith [hs n t, hs N t])
  calc
    ‖f n t‖ ≤ ‖f n t - f N t‖ + ‖f N t‖ := by
      simpa only [sub_add_cancel] using norm_add_le (f n t - f N t) (f N t)
    _ ≤ C * (2 * R) + ‖f N‖ :=
      add_le_add ((hd t N n le_rfl hn).trans (mul_le_mul_of_nonneg_left hs' hC))
        ((f N).norm_coe_le_norm t)
    _ = _ := add_comm _ _

open private compact_time_value_bound from
  RicciFlow.Geometry.Flow.RicciFlow.NativeFullRowComparison in
open private finite_open_volume from
  RicciFlow.Geometry.Flow.RicciFlow.NativeFullRowVectorDomination in
private lemma scalar_uniform_bound
    (S : SolutionOn (I := I) (M := M) D) (k : ℝ → C^∞⟮I, M; ℝ⟯)
    (hk : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    {c T : ℝ} (hKD : Icc (c - T) c ⊆ D.regular)
    (A : TopologicalSpace.Opens M) [SigmaCompactSpace A]
    (hA : IsCompact (closure (A : Set M)))
    (s : ℕ → Icc (0 : ℝ) T →
      Lp ℝ 2 (riemannianVolumeMeasure I A ((S.family.metric c).restrictOpen A)))
    (hs : ∀ n t, ∀ᵐ x ∂riemannianVolumeMeasure I A ((S.family.metric c).restrictOpen A),
      0 ≤ s n t x ∧ s n t x ≤ k (c - t) (x : M)) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ n t, ‖s n t‖ ≤ R := by
  let μ := riemannianVolumeMeasure I A ((S.family.metric c).restrictOpen A)
  let : IsFiniteMeasure μ := finite_open_volume (S.family.metric c) hA A subset_closure
  obtain ⟨C, hC, hrow⟩ := compact_time_value_bound hk.continuousOn hA hKD
  let b : Lp ℝ 2 μ := (memLp_const C).toLp (fun _ : A => C)
  refine ⟨‖b‖, norm_nonneg _, fun n t => ?_⟩
  apply Lp.norm_le_norm_of_ae_le (g := b)
  filter_upwards [hs n t, (memLp_const C : MemLp (fun _ : A => C) 2 μ).coeFn_toLp]
    with x hx hb
  rw [hb, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hx.1, abs_of_nonneg hC]
  exact hx.2.trans ((le_abs_self _).trans (hrow
    ⟨c - t, sub_le_sub_left t.property.2 c, sub_le_self c t.property.1⟩
    x.val (subset_closure x.property)))

set_option maxHeartbeats 1200000 in
-- The proof specializes both scalar and vector native families on the same exhaustion.
private lemma time_limit_on_exhaustion
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (k : ℝ → C^∞⟮I, M; ℝ⟯)
    (hk : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    (hpos : ∀ t ∈ D.regular, ∀ x, 0 < k t x)
    (hheat : ∀ t ∈ D.regular, ∀ x,
      HasDerivAt (fun s => k s x)
        (-ΔG (S.family.metric t) (k t) x + metricScalarAt (S.family.metric t) x * k t x) t)
    {c T : ℝ} (hT : 0 < T) (hKD : Icc (c - T) c ⊆ D.regular)
    (U : ℕ → TopologicalSpace.Opens M) [∀ n, SigmaCompactSpace (U n)]
    (hU : ∀ n, IsCompact (closure (U n : Set M))) (hmono : Monotone U)
    (hcover : (⋃ n, (U n : Set M)) = univ)
    (F : ∀ n, NativeSlabEvolution (c := c) (solutionOnRestrictOpen S (U n)) hT)
    (b : ∀ n, Lp ℝ 2 (riemannianVolumeMeasure I (U n)
      ((S.family.metric c).restrictOpen (U n))))
    (hb : ∀ n, b n =ᵐ[riemannianVolumeMeasure I (U n)
      ((S.family.metric c).restrictOpen (U n))] (fun x : U n => k c (x : M)))
    (A : TopologicalSpace.Opens M) [SigmaCompactSpace A]
    (hA : IsCompact (closure (A : Set M)))
    (Z : ∀ x : M, TangentSpace I x)
    (hZ : @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)))
    (hunit : ∀ᵐ x ∂riemannianVolumeMeasure I M (S.family.metric c),
      (S.family.metric c).inner x (Z x) (Z x) ≤ 1) :
    let q := S.family.metric c
    let R := (exists_unique_native_vector_open_L2_restriction q A).choose
    let L := fun n => (exists_unique_native_vector_open_extension q (U n)).choose
    let Mult := fun n => (exists_unique_native_source_open_extension q (U n)
      Z hZ hunit).choose_spec.1.2.choose
    let v := fun (n : ℕ) (t : Icc (0 : ℝ) T) => R (L n ((F n).vectorL2 (Mult n (b n)) t))
    let pt := projIcc 0 T hT.le
    ∀ w : Icc (0 : ℝ) T → TensorL2 1 0 (q.restrictOpen A),
      (∀ t, Tendsto (fun n => v n t) atTop (𝓝 (w t))) →
      ∃ W : timeL2 (TensorL2 1 0 (q.restrictOpen A)) T,
        (W =ᵐ[timeMeasure T] fun r => w (pt r)) ∧
        ∃ V : ℕ → timeL2 (TensorL2 1 0 (q.restrictOpen A)) T,
          (∀ n, V n =ᵐ[timeMeasure T] fun r => v n (pt r)) ∧ Tendsto V atTop (𝓝 W) := by
  intro q R L Mult v pt w hw
  let Rs := (exists_unique_scalar_open_L2_restriction q A).choose
  let s := fun (n : ℕ) (t : Icc (0 : ℝ) T) =>
    Rs (scalarOpenL2Isometry q (U n) ((F n).scalarL2 (b n) t))
  obtain ⟨ws, hws⟩ := exists_native_local_scalar_row_limit S hS k hk hpos hheat hT hKD
    U hU hmono F b hb A hA
  have hs (n : ℕ) (t : Icc (0 : ℝ) T) :
      ∀ᵐ x ∂riemannianVolumeMeasure I A (q.restrictOpen A),
        0 ≤ s n t x ∧ s n t x ≤ k (c - t) (x : M) := by
    filter_upwards [(hws t).2.2.2.1 n, (hws t).2.2.1] with x hx hy
    exact ⟨hx.1, hx.2.trans hy.2⟩
  obtain ⟨R₀, hR₀, hsR⟩ := scalar_uniform_bound S k hk hKD A hA s hs
  obtain ⟨B, _hB, N, hall⟩ := exists_native_local_vector_row_limit S hS k hk hpos hheat
    hT hKD U hU hmono hcover F b hb A hA
  obtain ⟨_w₀, hw₀⟩ := hall Z hZ hunit
  let f : ℕ → C(Icc (0 : ℝ) T, TensorL2 1 0 (q.restrictOpen A)) := fun n =>
    ⟨v n, R.continuous.comp ((L n).continuous.comp ((F n).vectorL2 (Mult n (b n))).continuous)⟩
  have hd (t : Icc (0 : ℝ) T) (n m : ℕ) (hn : N ≤ n) (hm : N ≤ m) :
      ‖f m t - f n t‖ ≤ Real.sqrt B * ‖s m t - s n t‖ := (hw₀ t).2 n m hn hm
  obtain ⟨C, hC, hbound⟩ := bounded_tail_of_difference f s N (Real.sqrt B) R₀
    (Real.sqrt_nonneg B) hR₀ hsR hd
  have hcv (t : Icc (0 : ℝ) T) : Tendsto (fun n => f n t) atTop (𝓝 (w t)) := hw t
  exact time_l2_of_bounded_limit hT f w hcv N C hC hbound

private lemma identify_time_l2_limit
    {X : Type*} [NormedAddCommGroup X] {T : ℝ}
    (f : ℕ → ℝ → X) (w : ℝ → X) (W : timeL2 X T)
    (hW : W =ᵐ[timeMeasure T] w)
    (h : ∃ W' : timeL2 X T, (W' =ᵐ[timeMeasure T] w) ∧
      ∃ V : ℕ → timeL2 X T, (∀ n, V n =ᵐ[timeMeasure T] f n) ∧
        Tendsto V atTop (𝓝 W')) :
    ∃ V : ℕ → timeL2 X T, (∀ n, V n =ᵐ[timeMeasure T] f n) ∧
      Tendsto V atTop (𝓝 W) := by
  obtain ⟨W', hW', V, hV, hVL⟩ := h
  have he : W' = W := Lp.ext (hW'.trans hW.symm)
  exact ⟨V, hV, hVL.mono_right (congrArg nhds he).le⟩

set_option maxHeartbeats 600000 in
-- Elaborate the quantified family as a proposition before using its dependent witnesses.
private def canonicalTimeFamilyStatement
    (S : SolutionOn (I := I) (M := M) D) (k : ℝ → C^∞⟮I, M; ℝ⟯)
    {c T : ℝ} (hT : 0 < T)
    (hc : nativeCanonicalVectorRowLimitContract (c := c) S k hT) : Prop :=
  let q := S.family.metric c
  let O := {A : TopologicalSpace.Opens M // IsCompact (closure (A : Set M))}
  let : ∀ A : O, SigmaCompactSpace A.val := fun A => isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I A.val.isOpen)
  let Test := {Z : (∀ x : M, TangentSpace I x) //
    @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)) ∧
    ∀ᵐ x ∂riemannianVolumeMeasure I M q, q.inner x (Z x) (Z x) ≤ 1}
  let pt := projIcc 0 T hT.le
  ∀ (A : O) (Z : Test),
  ∃ w : timeL2 (TensorL2 1 0 (q.restrictOpen A.val)) T,
    (w =ᵐ[timeMeasure T] fun r => hc.choose A Z (pt r)) ∧
    ∀ (U : ℕ → TopologicalSpace.Opens M)
      (_hU : ∀ n, IsCompact (closure (U n : Set M))) (_hmono : Monotone U)
      (_hcover : (⋃ n, (U n : Set M)) = univ),
    let : ∀ n, SigmaCompactSpace (U n) := fun n => isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I (U n).isOpen)
    ∀ (F : ∀ n, NativeSlabEvolution (c := c) (solutionOnRestrictOpen S (U n)) hT)
      (b : ∀ n, Lp ℝ 2 (riemannianVolumeMeasure I (U n) (q.restrictOpen (U n))))
      (_hb : ∀ n, b n =ᵐ[riemannianVolumeMeasure I (U n) (q.restrictOpen (U n))]
        (fun x : U n => k c (x : M))),
    let R := (exists_unique_native_vector_open_L2_restriction q A.val).choose
    let L := fun n => (exists_unique_native_vector_open_extension q (U n)).choose
    let Mult := fun n => (exists_unique_native_source_open_extension q (U n)
      Z.val Z.property.1 Z.property.2).choose_spec.1.2.choose
    ∃ v : ℕ → timeL2 (TensorL2 1 0 (q.restrictOpen A.val)) T,
      (∀ n, v n =ᵐ[timeMeasure T]
        fun r => R (L n ((F n).vectorL2 (Mult n (b n)) (pt r)))) ∧
      Tendsto v atTop (𝓝 w)

set_option maxHeartbeats 4800000 in
-- Check two dependent exhaustion specializations and the canonical class identification.
private lemma time_family_of_canonical
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (k : ℝ → C^∞⟮I, M; ℝ⟯)
    (hk : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    (hpos : ∀ t ∈ D.regular, ∀ x, 0 < k t x)
    (hheat : ∀ t ∈ D.regular, ∀ x,
      HasDerivAt (fun s => k s x)
        (-ΔG (S.family.metric t) (k t) x + metricScalarAt (S.family.metric t) x * k t x) t)
    {c T : ℝ} (hT : 0 < T) (hKD : Icc (c - T) c ⊆ D.regular)
    (hc : nativeCanonicalVectorRowLimitContract (c := c) S k hT) :
    canonicalTimeFamilyStatement S k hT hc := by
  classical
  unfold canonicalTimeFamilyStatement
  intro q O _σO Test pt
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let K := CompactExhaustion.choice M
  let U : ℕ → TopologicalSpace.Opens M := fun n => ⟨interior (K n), isOpen_interior⟩
  have hU (n : ℕ) : IsCompact (closure (U n : Set M)) :=
    (K.isCompact n).of_isClosed_subset isClosed_closure
      (closure_minimal interior_subset (K.isCompact n).isClosed)
  have hmU : Monotone U := fun _ _ h => interior_mono (K.subset h)
  have hcU : (⋃ n, (U n : Set M)) = univ := by
    apply iUnion_eq_univ_iff.mpr
    intro x
    obtain ⟨n, hn⟩ := K.exists_mem x
    exact ⟨n + 1, K.subset_interior_succ n hn⟩
  let : ∀ n, SigmaCompactSpace (U n) := fun n => isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I (U n).isOpen)
  obtain ⟨F0, b0, hb0, _hcmp⟩ := exists_native_coherent_row_family S hS k hk hpos hheat hT hKD
  let F := fun n => F0 ⟨U n, hU n⟩
  let b := fun n => b0 ⟨U n, hU n⟩
  have hb (n) : b n =ᵐ[riemannianVolumeMeasure I (U n) (q.restrictOpen (U n))]
      (fun x : U n => k c (x : M)) := (hb0 ⟨U n, hU n⟩).1
  intro A Z
  let w : Icc (0 : ℝ) T → TensorL2 1 0 (q.restrictOpen A.val) := hc.choose A Z
  have href := hc.choose_spec.1 A Z U hU hmU hcU F b hb
  obtain ⟨W, hW, _hV⟩ := time_limit_on_exhaustion S hS k hk hpos hheat hT hKD U hU hmU hcU
    F b hb A.val A.property Z.val Z.property.1 Z.property.2 w href
  refine ⟨W, hW, ?_⟩
  intro U' hU' hmU' hcU' _σU' F' b' hb' R' L' Mult'
  have hother := hc.choose_spec.1 A Z U' hU' hmU' hcU' F' b' hb'
  have hh := time_limit_on_exhaustion S hS k hk hpos hheat hT hKD U' hU' hmU' hcU'
    F' b' hb' A.val A.property Z.val Z.property.1 Z.property.2 w hother
  exact identify_time_l2_limit
    (fun n r => R' (L' n ((F' n).vectorL2 (Mult' n (b' n)) (pt r))))
    (fun r => w (pt r)) W hW hh


set_option maxHeartbeats 600000 in
-- Match the physical witness to the previously checked dependent time-L2 family.
/-- Every original proper exhaustion converges locally in time L2
to the actual canonical density. -/
theorem exists_native_canonical_vector_time_limit
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (k : ℝ → C^∞⟮I, M; ℝ⟯)
    (hk : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    (hpos : ∀ t ∈ D.regular, ∀ x, 0 < k t x)
    (hheat : ∀ t ∈ D.regular, ∀ x,
      HasDerivAt (fun s => k s x)
        (-ΔG (S.family.metric t) (k t) x + metricScalarAt (S.family.metric t) x * k t x) t)
    {c T : ℝ} (hT : 0 < T) (hKD : Icc (c - T) c ⊆ D.regular) :
    nativeCanonicalVectorTimeLimitContract (c := c) S k hT := by
  unfold nativeCanonicalVectorTimeLimitContract
  intro q O _σO Test pt
  let hp : nativeCanonicalVectorPhysicalBoundContract (c := c) S k hT :=
    exists_native_canonical_vector_physical_bound S hS k hk hpos hheat hT hKD
  refine ⟨hp, ?_⟩
  intro hc
  exact time_family_of_canonical S hS k hk hpos hheat hT hKD hc

end DifferentialGeometry.PDE.RicciFlow
end
