/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorLocalL2WeightTime

/-! # Native local H1 representatives of the canonical quotient field -/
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

/-- The same canonical density has a unique native cutoff/row Bochner H1 field;
the bound is selected before the original measurable unit terminal test. -/
def nativeCanonicalQuotientH1Contract
    (S : SolutionOn (I := I) (M := M) D) (k : ℝ → C^∞⟮I, M; ℝ⟯)
    {c T : ℝ} (hT : 0 < T) : Prop :=
  let q := S.family.metric c
  let O := {V : TopologicalSpace.Opens M // IsCompact (closure (V : Set M))}
  let : ∀ V : O, SigmaCompactSpace V.val := fun V => isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I V.val.isOpen)
  let Test := {Z : (∀ x : M, TangentSpace I x) //
    @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)) ∧
    ∀ᵐ x ∂riemannianVolumeMeasure I M q, q.inner x (Z x) (Z x) ≤ 1}
  let pt := projIcc 0 T hT.le
  ∃ ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT,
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
                (hc.choose V Z (pt r))) ∧ ‖Y‖ ^ 2 ≤ M₀

private lemma weighted_time_image
    {X Y H₁ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup H₁] [NormedSpace ℝ H₁]
    (T : ℝ) (j : H₁ →L[ℝ] Y) (R : X →L[ℝ] Y)
    (P₀ P : ℝ → X →L[ℝ] X) (PU : ℝ → Y →L[ℝ] Y)
    (B : timeL2 Y T →L[ℝ] timeL2 Y T)
    (s : timeL2 H₁ T) (v : timeL2 Y T) (f : ℝ → X)
    (hP : ∀ r, P₀ r = P r) (hR : ∀ r x, R (P r x) = PU r (R x))
    (hs : (fun r => j (s r)) =ᵐ[timeMeasure T] fun r => R (P₀ r (f r)))
    (hv : v =ᵐ[timeMeasure T] fun r => R (f r))
    (hB : B v =ᵐ[timeMeasure T] fun r => PU r (v r)) :
    j.compLpL 2 (timeMeasure T) s = B v := by
  apply Lp.ext
  filter_upwards [j.coeFn_compLpL s, hs, hv, hB] with r hj hs₁ hv₁ hB₁
  calc
    j.compLpL 2 (timeMeasure T) s r = j (s r) := hj
    _ = R (P₀ r (f r)) := hs₁
    _ = R (P r (f r)) := congrArg (fun Q => R (Q (f r))) (hP r)
    _ = PU r (R (f r)) := hR r (f r)
    _ = PU r (v r) := congrArg (fun z : Y => PU r z) hv₁.symm
    _ = B v r := hB₁.symm

private lemma h1_of_native_l2_limit (g : SmoothRiemannianMetric I M) (T M₀ : ℝ)
    (hM₀ : 0 ≤ M₀) (s : ℕ → timeL2 (TensorH1Compl g 1 0) T)
    (u : timeL2 (TensorL2 1 0 g) T) (w : ℝ → TensorL2 1 0 g)
    (hu : u =ᵐ[timeMeasure T] w) (hs : ∀ n, ‖s n‖ ^ 2 ≤ M₀)
    (hlim : Tendsto (fun n => (TensorH1ComplToTensorL2 g 1 0).compLpL
      2 (timeMeasure T) (s n)) atTop (𝓝 u)) :
    ∃! a : timeL2 (TensorH1Compl g 1 0) T,
      ((fun r => TensorH1ComplToTensorL2 g 1 0 (a r)) =ᵐ[timeMeasure T] w) ∧
      ‖a‖ ^ 2 ≤ M₀ := by
  let j := TensorH1ComplToTensorL2 g 1 0
  let J := j.compLpL 2 (timeMeasure T)
  let R₀ : NNReal := ⟨Real.sqrt M₀, Real.sqrt_nonneg M₀⟩
  have hsR (n : ℕ) : ‖s n‖ ≤ (R₀ : ℝ) := Real.le_sqrt_of_sq_le (hs n)
  obtain ⟨a, _ι, _hι, haJ, huniq, _hweak, haR, _hl, _hg⟩ :=
    native_vector_time_H1_weak_compactness g T s u R₀ hsR hlim
  have haid : (fun r => j (a r)) =ᵐ[timeMeasure T] w := by
    have he : J a =ᵐ[timeMeasure T] u :=
      Eventually.of_forall fun r => congrArg (fun f : timeL2 (TensorL2 1 0 g) T => f r) haJ
    exact (j.coeFn_compLpL a).symm.trans (he.trans hu)
  refine ⟨a, ⟨haid, (Real.le_sqrt (norm_nonneg a) hM₀).mp haR⟩, ?_⟩
  intro a' ha'
  apply huniq
  have he : J a' = J a := Lp.ext
    ((j.coeFn_compLpL a').trans (ha'.1.trans (haid.symm.trans (j.coeFn_compLpL a).symm)))
  exact he.trans haJ

private def canonicalQuotientTimeWitnessStatement
    (S : SolutionOn (I := I) (M := M) D) (k : ℝ → C^∞⟮I, M; ℝ⟯)
    {c T : ℝ} (hT : 0 < T)
    (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT) : Prop :=
  let q := S.family.metric c
  let O := {V : TopologicalSpace.Opens M // IsCompact (closure (V : Set M))}
  let : ∀ V : O, SigmaCompactSpace V.val := fun V => isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I V.val.isOpen)
  let Test := {Z : (∀ x : M, TangentSpace I x) //
    @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)) ∧
    ∀ᵐ x ∂riemannianVolumeMeasure I M q, q.inner x (Z x) (Z x) ≤ 1}
  let pt := projIcc 0 T hT.le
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
              (hc.choose V Z (pt r))) ∧ ‖Y‖ ^ 2 ≤ M₀

set_option maxHeartbeats 4800000 in
-- Check the abstract canonical time witness and actual exhaustion specializations.
private theorem quotient_from_time_witness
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
    (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT) :
    canonicalQuotientTimeWitnessStatement S k hT ht := by
  classical
  unfold canonicalQuotientTimeWitnessStatement
  intro q O _σO Test pt hc V χ hχ hcomp hsupp qV ψ
  let J₀ := {t : ℝ | c - t ∈ D.regular}
  have hJ₀ : IsOpen J₀ := D.regular_isOpen.preimage (continuous_const.sub continuous_id)
  let φ := fun p : ℝ × M => χ p.2 / k (c - p.1) p.2
  have hm : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
      (fun p : ℝ × M => (c - p.1, p.2)) :=
    (contMDiff_const.sub contMDiff_fst).prodMk contMDiff_snd
  have hkJ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
      (fun p : ℝ × M => k (c - p.1) p.2) (J₀ ×ˢ (univ : Set M)) :=
    hk.comp hm.contMDiffOn (fun p hp => ⟨hp.1, mem_univ p.2⟩)
  have hφ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ φ (J₀ ×ˢ (univ : Set M)) :=
    (hχ.comp contMDiff_snd).contMDiffOn.div₀ hkJ
      (fun p hp => (hpos (c - p.1) hp.1 p.2).ne')
  have hsφ (t : ℝ) (_ht : t ∈ J₀) : tsupport (fun x => φ (t, x)) ⊆ tsupport χ := by
    dsimp only [φ]
    simp only [div_eq_mul_inv]
    exact tsupport_mul_subset_left
  have hreg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : t ∈ J₀ :=
    hKD ⟨sub_le_sub_left ht.2 c, sub_le_self c ht.1⟩
  obtain ⟨A, hA, hs, ha, _hP, _hPU, hres, B, hB, _hBu⟩ :=
    exists_native_vector_local_L2_weight_time q V.val hJ₀ φ hφ hcomp hsφ hT hreg
  obtain ⟨A₀, _B₀, hA₀, _hB₀, hs₀, ha₀, _hb₀, M₀, hM₀, hY⟩ :=
    native_uniform_local_quotient_time S hS k hk hpos hheat hT hKD
      V.val V.property χ hχ hcomp hsupp hki hkm
  refine ⟨A, hA, (fun t => (hs t).comp contMDiff_subtype_val),
    (fun t x => ha t x), M₀, hM₀, ?_⟩
  intro Z
  obtain ⟨W, hW, hseq⟩ := ht.choose_spec V Z
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let K := CompactExhaustion.choice M
  let U : ℕ → TopologicalSpace.Opens M :=
    fun n => V.val ⊔ ⟨interior (K n), isOpen_interior⟩
  have hU (n : ℕ) : IsCompact (closure (U n : Set M)) := by
    change IsCompact (closure ((V.val : Set M) ∪ interior (K n)))
    rw [closure_union]
    exact V.property.union ((K.isCompact n).of_isClosed_subset isClosed_closure
      (closure_minimal interior_subset (K.isCompact n).isClosed))
  have hmU : Monotone U := fun _ _ h => sup_le_sup_left (interior_mono (K.subset h)) V.val
  have hcU : (⋃ n, (U n : Set M)) = univ := by
    apply iUnion_eq_univ_iff.mpr
    intro x
    obtain ⟨n, hn⟩ := K.exists_mem x
    exact ⟨n + 1, Or.inr (K.subset_interior_succ n hn)⟩
  have hVU (n : ℕ) : V.val ≤ U n := le_sup_left
  let : ∀ n, SigmaCompactSpace (U n) := fun n => isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I (U n).isOpen)
  obtain ⟨F₀, b₀, hb₀, _hcmp⟩ := exists_native_coherent_row_family S hS k hk hpos hheat hT hKD
  let F := fun n => F₀ ⟨U n, hU n⟩
  let b := fun n => b₀ ⟨U n, hU n⟩
  have hb (n) : b n =ᵐ[riemannianVolumeMeasure I (U n) (q.restrictOpen (U n))]
      (fun x : U n => k c (x : M)) := (hb₀ ⟨U n, hU n⟩).1
  let R := (exists_unique_native_vector_open_L2_restriction q V.val).choose
  let L := fun n => (exists_unique_native_vector_open_extension q (U n)).choose
  let Mult := fun n => (exists_unique_native_source_open_extension q (U n)
    Z.val Z.property.1 Z.property.2).choose_spec.1.2.choose
  obtain ⟨v, hv, hvlim⟩ := hseq U hU hmU hcU F b hb
  have hy (n : ℕ) := hY (U n) (hVU n) (hU n) (F n) Z.val Z.property.1 Z.property.2 (b n) (hb n)
  let s : ℕ → timeL2 (TensorH1Compl qV 1 0) T := fun n => (hy n).choose
  have hsSpec (n : ℕ) := (hy n).choose_spec.1
  let j := TensorH1ComplToTensorL2 qV 1 0
  let J := j.compLpL 2 (timeMeasure T)
  have hsbound (n : ℕ) : ‖s n‖ ^ 2 ≤ M₀ := (hsSpec n).2
  let P₀ := fun r => vectorL2Mul q (fun x => χ x / k (c - pt r) x)
    (hs₀ (pt r)) A₀ hA₀ (ha₀ (pt r))
  let P := fun r => vectorL2Mul q (fun x => φ (pt r, x)) (hs (pt r)) A hA (ha (pt r))
  let PU := fun r => vectorL2Mul qV (ψ (pt r))
    ((hs (pt r)).comp contMDiff_subtype_val) A hA (fun x => ha (pt r) x)
  have hPweight (r : ℝ) : P₀ r = P r :=
    vectorL2Mul_bounds_independent q _ _ A₀ A hA₀ hA (ha₀ (pt r)) (ha (pt r))
  have hJs (n : ℕ) : J (s n) = B (v n) :=
    weighted_time_image T j R P₀ P PU B (s n) (v n)
      (fun r => L n ((F n).vectorL2 (Mult n (b n)) (pt r))) hPweight
      (fun r x => hres (pt r) x) (hsSpec n).1 (hv n) (hB.1 (v n))
  have hslim : Tendsto (fun n => J (s n)) atTop (𝓝 (B W)) := by
    exact (hB.2.2 v W hvlim).congr' (Eventually.of_forall fun n => (hJs n).symm)
  have hu : B W =ᵐ[timeMeasure T] fun r => PU r (hc.choose V Z (pt r)) := by
    exact (hB.1 W).trans (hW.mono fun r hr =>
      congrArg (fun z : TensorL2 1 0 qV => PU r z) hr)
  exact h1_of_native_l2_limit qV T M₀ hM₀ s (B W)
    (fun r => PU r (hc.choose V Z (pt r))) hu hsbound hslim

set_option maxHeartbeats 600000 in
-- Instantiate the previously constructed dependent canonical time witness.
/-- The original canonical density divided by its row has local spatial H1 regularity. -/
theorem native_canonical_quotient_H1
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
    (hkm : (∫ x, k c x ∂riemannianVolumeMeasure I M (S.family.metric c)) ≤ 1) :
    nativeCanonicalQuotientH1Contract (c := c) S k hT := by
  unfold nativeCanonicalQuotientH1Contract
  intro q O _σO Test pt
  let ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT :=
    exists_native_canonical_vector_time_limit S hS k hk hpos hheat hT hKD
  refine ⟨ht, ?_⟩
  exact quotient_from_time_witness S hS k hk hpos hheat hT hKD hki hkm ht

end DifferentialGeometry.PDE.RicciFlow
end
