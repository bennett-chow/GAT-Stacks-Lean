import IndexTheory.Index.DeltaPieces
import IndexTheory.Index.H4GraphRefine
import Mathlib.Tactic.Linter

/-!
# P7e: the fourth `Q`-frame jets of one refined piece

Fix a chart `c`, a `Q`-trivialization point `d`, a spin-frame point `b'` and a cutoff `ρ` supported
in all three. Suppose three standard bounds:
* (`h8a`) the ordered jets through order three of spin-frame chart vectors of cutoffs supported in
  all three sets are bounded by a fixed nonnegative quantity `B₃ α` (the literal `Q`-frame H3 norm);
* (`h8b`) the ordered jets through order four of the `Q`-frame chart vector of `ρ α` are bounded by
  those of its spin-frame chart vector;
* (`hC6`) the third ordered chart derivatives of the `(complexCore C)` chart coordinates of
  `ρ d⁺α` are bounded by a fixed nonnegative quantity `A₃ α` (the literal H3 norm of `d⁺α`).

Then every fourth ordered derivative of the `Q`-frame chart vector of `ρ α` is bounded by one
constant times `A₃ α`, plus the third chart derivatives of the pullback of `ρ δα` (summed over
words), plus `B₃ α` (`exists_piece_bound`). The proof chooses a nested cutoff and applies P7c.

`exists_C6_word_bound` turns a componentwise weak-Sobolev H3 bound for chart coordinates of
`C6`-valued sections into the third ordered-derivative bound used in `hC6`.
-/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.GardingPiece
open Bundle Set Filter Function MeasureTheory DifferentialGeometry MetricComplexCotangent
open CovectorChartZeroExtension4 HermitianSectionChartL2 HermitianSectionL2
open DifferentialGeometry.Analysis.Sobolev.Chart DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open OrderedWordNorm MetricCovectorFrameCoordinates4 SmoothRealCodifferential4 SmoothDPlus4
open CoulombFourthJet DeltaChartBound Spin4 Spin4.VariationWeitzenbock4 MetricComplexTwoForm4
open scoped Manifold ContDiff Topology ENNReal
local notation "R4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ R4))

section Euclidean
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- One weak partial of order at most `k` is bounded by the weak Sobolev norm of order `k`. -/
theorem eLpNorm_iterWeakPartial_le (f : E → ℝ) {j k : ℕ} (hj : j ≤ k) (β : Fin j → Fin n) :
    eLpNorm (iterWeakPartial 2 j β f univ) 2 volume ≤ iteratedWeakSobolevNorm k 2 f univ := by
  unfold iteratedWeakSobolevNorm
  rw [Measure.restrict_univ]
  calc eLpNorm (iterWeakPartial 2 j β f univ) 2 volume
      ≤ ∑ γ : Fin j → Fin n, eLpNorm (iterWeakPartial 2 j γ f univ) 2 volume :=
        Finset.single_le_sum (f := fun γ => eLpNorm (iterWeakPartial 2 j γ f univ) 2 volume)
          (fun _ _ => bot_le) (Finset.mem_univ β)
    _ ≤ _ := Finset.single_le_sum (f := fun i => ∑ γ : Fin i → Fin n,
          eLpNorm (iterWeakPartial 2 i γ f univ) 2 volume) (fun _ _ => bot_le)
          (Finset.mem_range.mpr (by omega))

/-- A componentwise weak H3 bound on a smooth compactly supported `ℂ⁶`-valued function bounds its
third ordered partials. -/
theorem orderedPartial_three_le_of_components {f : E → EuclideanSpace ℂ (Fin 6)}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) {N : ℝ≥0∞}
    (hre : ∀ r, iteratedWeakSobolevNorm 3 2 (fun y => (f y r).re) univ ≤ N)
    (him : ∀ r, iteratedWeakSobolevNorm 3 2 (fun y => (f y r).im) univ ≤ N)
    (u : Fin 3 → Fin n) :
    eLpNorm (orderedPartial 3 u f) 2 volume ≤ 12 * N := by
  have h := orderedPartial_eLpNorm_le_weak_components 3 u hf hc
  refine h.trans ?_
  calc (∑ r, eLpNorm (iterWeakPartial 2 3 u (fun x => (f x r).re) univ) 2 volume) +
        ∑ r, eLpNorm (iterWeakPartial 2 3 u (fun x => (f x r).im) univ) 2 volume
      ≤ (∑ _r : Fin 6, N) + ∑ _r : Fin 6, N :=
        add_le_add (Finset.sum_le_sum fun r _ => (eLpNorm_iterWeakPartial_le _ le_rfl u).trans (hre r))
          (Finset.sum_le_sum fun r _ => (eLpNorm_iterWeakPartial_le _ le_rfl u).trans (him r))
    _ = 12 * N := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← add_mul]
        norm_num

end Euclidean

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {ι : Type*} (C : SpinCCocycle4 I M ι) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  {κ : Type*} (Q : MetricCoframeCover g κ)

omit [BoundarylessManifold I M] [T2Space M] in
/-- **C6 words.** A componentwise weak H3 bound for the chart coordinates of `C6` sections gives
one constant for all their third ordered chart derivatives. -/
theorem exists_C6_word_bound (c d : M) (χ : C^∞⟮I,M;ℝ⟯)
    (hχc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
    (hχd : tsupport (χ : M → ℝ) ⊆ (trivializationAt C6 (complexCore C).Fiber d).baseSet)
    (N : ContMDiffSection I C6 ∞ (complexCore C).Fiber → ℝ)
    (h : ∃ K : ℝ, 0 < K ∧ ∀ (s : ContMDiffSection I C6 ∞ (complexCore C).Fiber) (r : Fin 6),
      (MemWkp 3 2 (fun y => (chartCoordinatesLinear I c d (χ : M → ℝ) s y r).re) univ ∧
       iteratedWeakSobolevNorm 3 2 (fun y => (chartCoordinatesLinear I c d (χ : M → ℝ) s y r).re)
         univ ≤ ENNReal.ofReal K * ENNReal.ofReal (N s)) ∧
      (MemWkp 3 2 (fun y => (chartCoordinatesLinear I c d (χ : M → ℝ) s y r).im) univ ∧
       iteratedWeakSobolevNorm 3 2 (fun y => (chartCoordinatesLinear I c d (χ : M → ℝ) s y r).im)
         univ ≤ ENNReal.ofReal K * ENNReal.ofReal (N s)))
    (hN : ∀ s, 0 ≤ N s) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (s : ContMDiffSection I C6 ∞ (complexCore C).Fiber)
      (u : Fin 3 → Fin (Module.finrank ℝ R4)),
      (eLpNorm (orderedPartial 3 u (chartCoordinatesLinear I c d (χ : M → ℝ) s)) 2 volume).toReal ≤
        K * N s := by
  obtain ⟨K, hK, hb⟩ := h
  refine ⟨12 * K, by positivity, fun s u => ?_⟩
  have hf := chartCoordinates_contDiff I c d χ.contMDiff hχc hχd s
  have hc := chartCoordinates_hasCompactSupport I c d hχc s
  have hle := orderedPartial_three_le_of_components hf hc
    (N := ENNReal.ofReal K * ENNReal.ofReal (N s)) (fun r => (hb s r).1.2) (fun r => (hb s r).2.2) u
  have ht := ENNReal.toReal_mono (by simp [ENNReal.mul_eq_top]) hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hK.le,
    ENNReal.toReal_ofReal (hN s)] at ht
  norm_num at ht
  linarith

variable [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- **P7e.** The fourth `Q`-frame chart jets of one refined piece. -/
theorem exists_piece_bound (c d b' : M) (ρ : C^∞⟮I,M;ℝ⟯)
    (hρc : tsupport (ρ : M → ℝ) ⊆ (chartAt H c).source)
    (hρd : tsupport (ρ : M → ℝ) ⊆ (trivializationAt C4 Q.complexCore.Fiber d).baseSet)
    (hρb : tsupport (ρ : M → ℝ) ⊆ C.baseSet (C.indexAt b'))
    (A₃ B₃ : SmoothRealOneForm (I := I) (M := M) → ℝ)
    (hA₃ : ∀ α, 0 ≤ A₃ α) (hB₃ : ∀ α, 0 ≤ B₃ α)
    (h8a : ∀ (χ : C^∞⟮I,M;ℝ⟯) (_hχc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
      (hχb : tsupport (χ : M → ℝ) ⊆ C.baseSet (C.indexAt b'))
      (_hχd : tsupport (χ : M → ℝ) ⊆ (trivializationAt C4 Q.complexCore.Fiber d).baseSet),
      ∃ D : ℝ, 0 < D ∧ ∀ α : SmoothRealOneForm (I := I) (M := M),
        orderedJetNorm 3 (chartZeroVector (spinMetricCover C q hq) c b' χ hχb α) ≤
          ENNReal.ofReal D * ENNReal.ofReal (B₃ α))
    (h8b : ∃ K : ℝ, 0 ≤ K ∧ ∀ α : SmoothRealOneForm (I := I) (M := M),
      orderedJetNorm 4 (chartZeroVector Q c d ρ hρd α) ≤
        ENNReal.ofReal K * orderedJetNorm 4 (chartZeroVector (spinMetricCover C q hq) c b' ρ hρb α))
    (hC6 : ∃ K : ℝ, 0 ≤ K ∧ ∀ (α : SmoothRealOneForm (I := I) (M := M))
      (u : Fin 3 → Fin (Module.finrank ℝ R4)),
      (eLpNorm (orderedPartial 3 u (chartCoordinatesLinear I c b' (ρ : M → ℝ)
        (dPlus C g q hm hq α))) 2 volume).toReal ≤ K * A₃ α) :
    ∃ Kp : ℝ, 0 ≤ Kp ∧ ∀ (α : SmoothRealOneForm (I := I) (M := M))
      (w₀ : Fin 4 → Fin (Module.finrank ℝ R4)),
      (eLpNorm (orderedPartial 4 w₀ (chartZeroVector Q c d ρ hρd α)) 2 volume).toReal ≤
        Kp * (A₃ α + (∑ w : Fin 4 → Fin (Module.finrank ℝ R4),
          (eLpNorm (orderedPartial 3 (fun i => w i.castSucc)
            (pushed I c (fun x => ρ x * delta0 Q α x))) 2 volume).toReal) + B₃ α) := by
  classical
  let Qs := spinMetricCover C q hq
  -- a nested cutoff in all three domains
  have hΩ : IsOpen ((chartAt H c).source ∩ C.baseSet (C.indexAt b') ∩
      (trivializationAt C4 Q.complexCore.Fiber d).baseSet) :=
    ((chartAt H c).open_source.inter (C.isOpen_baseSet _)).inter
      (trivializationAt C4 Q.complexCore.Fiber d).open_baseSet
  obtain ⟨η₀, hη₀, -, hηΩ, he, -⟩ := NestedChartCutoff.exists_smooth_cutoff_of_compact_subset I
    (isClosed_tsupport (ρ : M → ℝ)).isCompact hΩ (fun x hx => ⟨⟨hρc hx, hρb hx⟩, hρd hx⟩)
  let η : C^∞⟮I,M;ℝ⟯ := ⟨η₀, hη₀⟩
  have hηc : tsupport (η : M → ℝ) ⊆ (chartAt H c).source := fun x hx => (hηΩ hx).1.1
  have hηb : tsupport (η : M → ℝ) ⊆ C.baseSet (C.indexAt b') := fun x hx => (hηΩ hx).1.2
  have hηd : tsupport (η : M → ℝ) ⊆ (trivializationAt C4 Q.complexCore.Fiber d).baseSet :=
    fun x hx => (hηΩ hx).2
  have hone : ∀ x ∈ tsupport (ρ : M → ℝ), η x = 1 := fun x hx => he.self_of_nhdsSet x hx
  -- the constants
  obtain ⟨Dρ, hDρ, h3ρ⟩ := h8a ρ hρc hρb hρd
  obtain ⟨Dη, hDη, h3η⟩ := h8a η hηc hηb hηd
  obtain ⟨K8, hK8, h4⟩ := h8b
  obtain ⟨KC, hKC, hc6⟩ := hC6
  choose D7 hD7 h7 using fun w => exists_fourth_jet_bound C g q hm hq c b' ρ η hρc hρb hηc hηb
    hone w
  have hD7s : 0 ≤ ∑ w, D7 w := Finset.sum_nonneg fun w _ => hD7 w
  refine ⟨K8 * (Dρ + (∑ w, D7 w) * (1 + KC + Dρ + Dη)), by positivity, ?_⟩
  intro α w₀
  let vQ := chartZeroVector Q c d ρ hρd α
  let vS := chartZeroVector Qs c b' ρ hρb α
  obtain ⟨hvQ, hvQc, -⟩ := chartZeroVector_regular Q c d ρ hρc hρd α
  obtain ⟨hvS, hvSc, -⟩ := chartZeroVector_regular Qs c b' ρ hρc hρb α
  have hfinS : ∀ (j : ℕ) (β : Fin j → Fin (Module.finrank ℝ R4)),
      eLpNorm (orderedPartial j β vS) 2 volume ≠ ⊤ := fun j β =>
    (memLp_orderedPartial j β hvS hvSc).eLpNorm_ne_top
  have hJ3fin : orderedJetNorm 3 vS ≠ ⊤ := ThirdOrderCommutator.orderedJetNorm_three_ne_top hvS hvSc
  have hJ4fin : orderedJetNorm 4 vS ≠ ⊤ := by
    unfold orderedJetNorm
    exact (ENNReal.sum_lt_top.mpr fun j _ => ENNReal.sum_lt_top.mpr fun β _ =>
      (hfinS j β).lt_top).ne
  have hJ4Qfin : orderedJetNorm 4 vQ ≠ ⊤ := by
    unfold orderedJetNorm
    exact (ENNReal.sum_lt_top.mpr fun j _ => ENNReal.sum_lt_top.mpr fun β _ =>
      (memLp_orderedPartial j β hvQ hvQc).eLpNorm_lt_top).ne
  -- step 1: the Q-frame word by the spin-frame fourth jets
  have s1 : (eLpNorm (orderedPartial 4 w₀ vQ) 2 volume).toReal ≤ K8 * (orderedJetNorm 4 vS).toReal := by
    have h := (eLpNorm_orderedPartial_le_orderedJetNorm vQ (j := 4) (k := 4) le_rfl w₀).trans (h4 α)
    have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hJ4fin) h
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK8] at ht
  -- step 2: split the fourth jet norm
  have s2 : (orderedJetNorm 4 vS).toReal = (orderedJetNorm 3 vS).toReal +
      ∑ w : Fin 4 → Fin (Module.finrank ℝ R4), (eLpNorm (orderedPartial 4 w vS) 2 volume).toReal := by
    have hsplit : orderedJetNorm 4 vS = orderedJetNorm 3 vS +
        ∑ w : Fin 4 → Fin (Module.finrank ℝ R4), eLpNorm (orderedPartial 4 w vS) 2 volume := by
      unfold orderedJetNorm
      rw [Finset.sum_range_succ]
    rw [hsplit, ENNReal.toReal_add hJ3fin (by simp [ENNReal.sum_eq_top, hfinS]),
      ENNReal.toReal_sum (fun w _ => hfinS 4 w)]
  -- step 3: the lower jets
  have s3 : ∀ (χ : C^∞⟮I,M;ℝ⟯) (hχb : tsupport (χ : M → ℝ) ⊆ C.baseSet (C.indexAt b')) (D : ℝ),
      0 < D → orderedJetNorm 3 (chartZeroVector Qs c b' χ hχb α) ≤
        ENNReal.ofReal D * ENNReal.ofReal (B₃ α) →
      (orderedJetNorm 3 (chartZeroVector Qs c b' χ hχb α)).toReal ≤ D * B₃ α := by
    intro χ hχb D hD h
    have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) h
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hD.le, ENNReal.toReal_ofReal (hB₃ α)] at ht
  have j3ρ := s3 ρ hρb Dρ hDρ (h3ρ α)
  have j3η := s3 η hηb Dη hDη (h3η α)
  -- step 4: each spin-frame fourth word
  let δw : (Fin 4 → Fin (Module.finrank ℝ R4)) → ℝ := fun w =>
    (eLpNorm (orderedPartial 3 (fun i => w i.castSucc)
      (pushed I c (fun x => ρ x * delta0 Q α x))) 2 volume).toReal
  have hδw : ∀ w, 0 ≤ δw w := fun w => ENNReal.toReal_nonneg
  have s4 : ∀ w, (eLpNorm (orderedPartial 4 w vS) 2 volume).toReal ≤
      D7 w * (δw w + KC * A₃ α + Dρ * B₃ α + Dη * B₃ α) := by
    intro w
    have h := h7 w α
    rw [delta0_cover_eq Qs Q α] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (hD7 w))
    have := hc6 α (fun i => w i.castSucc)
    linarith
  have hΔ : ∀ w, δw w ≤ ∑ w', δw w' := fun w =>
    Finset.single_le_sum (f := δw) (fun w' _ => hδw w') (Finset.mem_univ w)
  have hA := hA₃ α
  have hB := hB₃ α
  have hΔs := Finset.sum_nonneg fun w (_ : w ∈ Finset.univ) => hδw w
  have s5 : ∑ w : Fin 4 → Fin (Module.finrank ℝ R4), (eLpNorm (orderedPartial 4 w vS) 2 volume).toReal ≤
      (∑ w, D7 w) * ((∑ w', δw w') + KC * A₃ α + Dρ * B₃ α + Dη * B₃ α) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun w _ => (s4 w).trans ?_
    apply mul_le_mul_of_nonneg_left _ (hD7 w)
    linarith [hΔ w]
  calc (eLpNorm (orderedPartial 4 w₀ vQ) 2 volume).toReal
      ≤ K8 * (orderedJetNorm 4 vS).toReal := s1
    _ ≤ K8 * (Dρ * B₃ α + (∑ w, D7 w) * ((∑ w', δw w') + KC * A₃ α + Dρ * B₃ α + Dη * B₃ α)) := by
        rw [s2]
        exact mul_le_mul_of_nonneg_left (add_le_add j3ρ s5) hK8
    _ ≤ _ := by
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hK8
        nlinarith [mul_nonneg hD7s hΔs, mul_nonneg hD7s hA, mul_nonneg hD7s hB,
          mul_nonneg (mul_nonneg hD7s hKC) hA, mul_nonneg (mul_nonneg hD7s hDρ.le) hB,
          mul_nonneg (mul_nonneg hD7s hDη.le) hB, mul_nonneg hDρ.le hA, mul_nonneg hDρ.le hΔs,
          mul_nonneg hD7s (mul_nonneg hKC hΔs), mul_nonneg (mul_nonneg hD7s hDρ.le) hA,
          mul_nonneg (mul_nonneg hD7s hDη.le) hA, mul_nonneg (mul_nonneg hD7s hKC) hB,
          mul_nonneg (mul_nonneg hD7s hDρ.le) hΔs, mul_nonneg (mul_nonneg hD7s hDη.le) hΔs,
          mul_nonneg (mul_nonneg hD7s hKC) hΔs]

end IndexTheory.Index.GardingPiece
#lint- only unusedArguments simpNF checkType synTaut
