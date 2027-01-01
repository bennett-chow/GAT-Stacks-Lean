/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.IntegralKernel.AmbientCausalJetBounds
import RicciFlow.Analysis.IntegralKernel.TimeSlabCharts
import RicciFlow.Analysis.IntegralKernel.SmoothResolvent

/-! # Actual finite resolvent regularity from ambient causal kernel data -/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold
open scoped Topology ContDiff Manifold ENNReal NNReal
namespace MeasureTheory
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- On compact endpoint coordinate neighborhoods, ambient finite regularity
and causality alone give actual correction regularity and uniform convergence
of every actual derivative series. All derivative bounds are derived. The
integration remains on the original slab, inside a larger endpoint carrier. -/
theorem compact_ambient_causal_resolvent
    (μ : Measure M) [SFinite μ] (a b V : ℝ) (hV : 0 ≤ V)
    (ρ : ℝ × M → ℝ≥0) (hρ : Measurable ρ)
    (hmass : ∀ r ∈ Icc a b, (∫⁻ z, (ρ (r, z) : ℝ≥0∞) ∂μ) ≤ ENNReal.ofReal V)
    {O : Set ℝ} (hO : IsOpen O) {R : (ℝ × M) → (ℝ × M) → ℝ} {m : ℕ}
    (hR : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) m
      (Function.uncurry R) ((O ×ˢ univ) ×ˢ (O ×ˢ univ)))
    (hz : ∀ x ∈ O ×ˢ (univ : Set M), ∀ y ∈ O ×ˢ (univ : Set M),
      x.1 ≤ y.1 → R x y = 0)
    {A B : ℝ} (hAB : A ≤ B) (hJO : Icc A B ⊆ O) (hJ : Icc a b ⊆ Icc A B)
    (c d : M) {K L : Set (ℝ × E)} (hK : IsCompact K) (hL : IsCompact L)
    (hKU : K ⊆ Ioo A B ×ˢ (extChartAt I c).target)
    (hLU : L ⊆ Ioo A B ×ˢ (extChartAt I d).target) :
    let ν := timeSlabMeasure μ a b ρ A B
    let F := fun x y => R (timeSlabEmbedding A B x) (timeSlabEmbedding A B y)
    let p := timeSlabChart (I := I) A B hAB c
    let q := timeSlabChart (I := I) A B hAB d
    ContDiffOn ℝ m (fun w : (ℝ × E) × (ℝ × E) =>
      leftKernelResolvent ν F (p w.1) (q w.2)) (interior K ×ˢ interior L) ∧
      (∀ n, ContDiffOn ℝ m (fun w : (ℝ × E) × (ℝ × E) =>
        leftKernelIterate ν F n (p w.1) (q w.2)) (interior K ×ˢ interior L)) ∧
      ∀ k ≤ m, TendstoUniformlyOn
        (fun N w => ∑ n ∈ Finset.range N, iteratedFDeriv ℝ k
          (fun z : (ℝ × E) × (ℝ × E) =>
            (-1 : ℝ) ^ (n + 1) * leftKernelIterate ν F n (p z.1) (q z.2)) w)
        (fun w => iteratedFDeriv ℝ k
          (fun z : (ℝ × E) × (ℝ × E) => leftKernelResolvent ν F (p z.1) (q z.2)) w)
        atTop (interior K ×ˢ interior L) ∧
        ∀ w ∈ interior K ×ˢ interior L,
          HasSum (fun n => iteratedFDeriv ℝ k
            (fun z : (ℝ × E) × (ℝ × E) =>
              (-1 : ℝ) ^ (n + 1) * leftKernelIterate ν F n (p z.1) (q z.2)) w)
            (iteratedFDeriv ℝ k
              (fun z : (ℝ × E) × (ℝ × E) => leftKernelResolvent ν F (p z.1) (q z.2)) w) := by
  let : SecondCountableTopology M := by
    let := I.secondCountableTopology
    exact ChartedSpace.secondCountable_of_sigmaCompact H M
  let Y := Icc A B × M
  let ν := timeSlabMeasure μ a b ρ A B
  let ι := timeSlabEmbedding (M := M) A B
  let F (x y : Y) := R (ι x) (ι y)
  let p := timeSlabChart (I := I) A B hAB c
  let q := timeSlabChart (I := I) A B hAB d
  let T := interior K
  let S := interior L
  let : IsFiniteMeasure ν := timeSlabMeasure_isFiniteMeasure μ a b V ρ hρ hmass A B
  have hι : Measurable ι := (measurableEmbedding_timeSlab A B).measurable
  have hpush : ν.map ι = spacetimeMeasure μ a b ρ := map_timeSlabMeasure μ a b ρ A B hJ
  have hF : Continuous (Function.uncurry F) := ambient_kernel_continuous_on_carrier hR hJO
  have hKT : K ⊆ O ×ˢ (extChartAt I c).target := fun u hu =>
    ⟨hJO ⟨(hKU hu).1.1.le, (hKU hu).1.2.le⟩, (hKU hu).2⟩
  have hLS : L ⊆ O ×ˢ (extChartAt I d).target := fun u hu =>
    ⟨hJO ⟨(hLU hu).1.1.le, (hLU hu).1.2.le⟩, (hLU hu).2⟩
  have hp (u : ℝ × E) (hu : u ∈ T) : ι (p u) = spacetimeChartPoint (I := I) c u :=
    timeSlabEmbedding_timeSlabChart_eq A B hAB c
      ⟨(hKU (interior_subset hu)).1.1.le, (hKU (interior_subset hu)).1.2.le⟩
  have hq (u : ℝ × E) (hu : u ∈ S) : ι (q u) = spacetimeChartPoint (I := I) d u :=
    timeSlabEmbedding_timeSlabChart_eq A B hAB d
      ⟨(hLU (interior_subset hu)).1.1.le, (hLU (interior_subset hu)).1.2.le⟩
  obtain ⟨hl, hjl⟩ := ambient_kernel_later_coordinate_jets hO hR c hJO
  obtain ⟨hr, hjr⟩ := ambient_kernel_earlier_coordinate_jets hO hR d hJO
  have hl' (z : Y) : ContDiffOn ℝ m (fun u => F (p u) z) T := by
    apply ((hl z).mono (interior_subset.trans hKT)).congr
    intro u hu
    change R (ι (p u)) (ι z) = _
    rw [hp u hu]
  have hr' (z : Y) : ContDiffOn ℝ m (fun u => F z (q u)) S := by
    apply ((hr z).mono (interior_subset.trans hLS)).congr
    intro u hu
    change R (ι z) (ι (q u)) = _
    rw [hq u hu]
  have hdl (k : ℕ) (u : ℝ × E) (hu : u ∈ T) (z : Y) :
      iteratedFDeriv ℝ k (fun v => F (p v) z) u =
        iteratedFDeriv ℝ k (fun v => R (spacetimeChartPoint (I := I) c v) (ι z)) u :=
    iteratedFDeriv_timeSlabChart_left A B hAB c R (ι z) (hKU (interior_subset hu)).1 k
  have hdr (k : ℕ) (u : ℝ × E) (hu : u ∈ S) (z : Y) :
      iteratedFDeriv ℝ k (fun v => F z (q v)) u =
        iteratedFDeriv ℝ k (fun v => R (ι z) (spacetimeChartPoint (I := I) d v)) u :=
    iteratedFDeriv_timeSlabChart_right A B hAB d R (ι z) (hLU (interior_subset hu)).1 k
  have hjl' (k : ℕ) (hk : k ≤ m) : ContinuousOn
      (fun w : (ℝ × E) × Y => iteratedFDeriv ℝ k (fun v => F (p v) w.2) w.1) (T ×ˢ univ) :=
    ((hjl k hk).mono (prod_mono (interior_subset.trans hKT) Subset.rfl)).congr
      (fun w hw => hdl k w.1 hw.1 w.2)
  have hjr' (k : ℕ) (hk : k ≤ m) : ContinuousOn
      (fun w : (ℝ × E) × Y => iteratedFDeriv ℝ k (fun v => F w.2 (q v)) w.1) (S ×ˢ univ) :=
    ((hjr k hk).mono (prod_mono (interior_subset.trans hLS) Subset.rfl)).congr
      (fun w hw => hdr k w.1 hw.1 w.2)
  obtain ⟨C, hC, hCb, hCl, hCr⟩ := ambient_causal_kernel_common_jet_bound
    hO hR hz hJO c d hK hL hKT hLS
  have hCl' (k : ℕ) (hk : k ≤ m) (u : ℝ × E) (hu : u ∈ T) (z : Y) :
      ‖iteratedFDeriv ℝ k (fun v => F (p v) z) u‖ ≤
        C * (if (ι z).1 < (ι (p u)).1 then 1 else 0) := by
    rw [hdl k u hu z, hp u hu]
    exact hCl k hk u (interior_subset hu) z
  have hCr' (k : ℕ) (hk : k ≤ m) (u : ℝ × E) (hu : u ∈ S) (z : Y) :
      ‖iteratedFDeriv ℝ k (fun v => F z (q v)) u‖ ≤
        C * (if (ι (q u)).1 < (ι z).1 then 1 else 0) := by
    rw [hdr k u hu z, hq u hu]
    exact hCr k hk u (interior_subset hu) z
  have htime (u : ℝ × E) (_hu : u ∈ T) (v : ℝ × E) (_hv : v ∈ S) :
      (ι (p u)).1 - (ι (q v)).1 ≤ B - A := by
    change (p u).1.val - (q v).1.val ≤ B - A
    linarith [(p u).1.property.2, (q v).1.property.1]
  have hjoint : ContDiffOn ℝ m
      (fun w : (ℝ × E) × (ℝ × E) => F (p w.1) (q w.2)) (T ×ˢ S) := by
    have hc := (contMDiffOn_spacetimeChartPoint c O m).mono (interior_subset.trans hKT)
    have hd := (contMDiffOn_spacetimeChartPoint d O m).mono (interior_subset.trans hLS)
    have hh : ContMDiffOn (𝓘(ℝ, ℝ × E).prod 𝓘(ℝ, ℝ × E)) 𝓘(ℝ, ℝ) m
        (fun w : (ℝ × E) × (ℝ × E) =>
          R (spacetimeChartPoint (I := I) c w.1) (spacetimeChartPoint (I := I) d w.2))
        (T ×ˢ S) := hR.comp
      ((hc.comp contMDiffOn_fst (fun _ h => h.1)).prodMk
        (hd.comp contMDiffOn_snd (fun _ h => h.2)))
      (fun w hw => ⟨⟨(hKT (interior_subset hw.1)).1, mem_univ _⟩,
        (hLS (interior_subset hw.2)).1, mem_univ _⟩)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hh
    apply hh.contDiffOn.congr
    intro w hw
    change R (ι (p w.1)) (ι (q w.2)) = _
    rw [hp w.1 hw.1, hq w.2 hw.2]
  refine ⟨?_, ?_, ?_⟩
  · exact contDiffOn_leftKernelResolvent_joint ν μ a b V hV ρ hρ hmass ι hι hpush F hF p q
      isOpen_interior isOpen_interior m hl' hjl' hr' hjr' C hC hCb hCl' hCr'
      (B - A) (sub_nonneg.mpr hAB) htime hjoint
  · intro n
    cases n with
    | zero => exact hjoint
    | succ n =>
      simpa only [leftKernelIterateWithSeed_self] using
        contDiffOn_leftKernelIterateWithSeed_joint ν F F hF p q
          isOpen_interior isOpen_interior m hl' hjl' hr' hjr' n
  · intro k hk
    refine ⟨?_, ?_⟩
    · exact tendstoUniformlyOn_iteratedFDeriv_leftKernelResolvent_joint
        ν μ a b V hV ρ hρ hmass ι hι hpush F hF p q isOpen_interior isOpen_interior m
        hl' hjl' hr' hjr' C hC hCb hCl' hCr' (B - A) (sub_nonneg.mpr hAB) htime hjoint k hk
    · exact hasSum_iteratedFDeriv_leftKernelResolvent_joint
        ν μ a b V hV ρ hρ hmass ι hι hpush F hF p q isOpen_interior isOpen_interior m
        hl' hjl' hr' hjr' C hC hCb hCl' hCr' (B - A) (sub_nonneg.mpr hAB) htime hjoint k hk

end MeasureTheory
