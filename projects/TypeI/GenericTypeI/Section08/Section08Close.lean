module

public import GenericTypeI.Section08.CubicTaylorFullClose

/-!
# Section 8: verified partial lemmas and blocked targets

This module ports the verified `x-w15-sec08-cubic-taylor` development to the
`s18-46b26b9` snapshot.  It contains:

* genuine uniqueness/measurability lemmas for the distinguished moment
  component (`sec08_isMomentComponent_unique`,
  `sec08_isMomentComponent_measurable`), and the special-case lemma
  `sec08_isMomentComponent_univ`;
* non-circular reductions of `prop:sharp-instant-gradient` (line 4290),
  `prop:integrated-slow-defect` (line 4548) and `thm:proper-dichotomy`
  (line 3695) from the explicit PDE inputs of the `x-w15` development.

The four headline targets (`lem:cubic-taylor`, `lem:moment-domain`,
`lem:static-cylinder-projection`, `lem:moment-two-estimates`) are **not**
proved.  In particular, no declaration here assumes their final inequalities:
the earlier conditional cubic bridge and the two circular `...Core` wrappers
have been removed.  The exact missing declarations are in `the project notes`;
`the project notes` records the status and the field-by-field audit of the three PDE
input structures.

The attempted existence proof for `lem:moment-domain` via a uniform upper bound
on `slicePotential` was withdrawn: on the actual heat kernel the potential grows
like `d²/(4τ)` away from the centre, so that bound is not a valid upstream fact.
Only the uniqueness half is retained.

Sources:
* Manuscript (`paper/generic-type-i.tex`), Section 8, lines 3673--4645.
* Statements: `GenericTypeI/Statements/Section08.lean`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory Set Topology
open DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open scoped ENNReal Topology BigOperators Manifold ContDiff

namespace GenericTypeI

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M]
variable [SigmaCompactSpace M] [T2Space M]
variable [CompactSpace M] [ConnectedSpace M]

local instance sec08CloseInst1 : MeasurableSpace M := borel M
local instance sec08CloseInst2 : BorelSpace M := ⟨rfl⟩

variable {T : ℝ} {hT : 0 < T}
variable {S : SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
variable {K : M → ℝ → M → ℝ → ℝ}

/-! ## Time continuity of the slice potential -/

omit [CompleteSpace E] [IsManifold I 1 M] in
/-- On a regular slice with a smooth positive density, the terminal potential is
continuous.  This is the only place where `HasSmoothDensity` enters the
component argument. -/
lemma sec08_continuous_terminalKernelPotential (z : TerminalKernel S K) (s : ℝ)
    (hd : HasSmoothDensityAt (S := S) (K := K) z s) (hsT : 0 < T - s) :
    Continuous (terminalKernelPotential (S := S) (K := K) z s) := by
  have hcont : Continuous (terminalKernelDensity (S := S) (K := K) z s) :=
    (terminalKernelDensity_contMDiff (S := S) (K := K) z hd).continuous
  have hpos : ∀ y : M, 0 < terminalKernelDensity (S := S) (K := K) z s y :=
    terminalKernelDensity_pos (S := S) (K := K) z hd
  have hpref : 0 < DifferentialGeometry.RicciFlow.Entropy.perelmanDensityPrefactor 3 (T - s) :=
    DifferentialGeometry.RicciFlow.Entropy.prefactor_pos 3 hsT
  unfold terminalKernelPotential DifferentialGeometry.RicciFlow.Entropy.perelmanPotential
  exact ((hcont.div_const _).log (fun y => (div_pos (hpos y) hpref).ne')).neg

omit [CompleteSpace E] [IsManifold I 1 M] in
/-- The slice potential is continuous on a regular slice. -/
lemma sec08_continuous_slicePotential (z : TerminalKernel S K) (s : ℝ)
    (hd : HasSmoothDensityAt (S := S) (K := K) z (T - Real.exp (-s)))
    (_hs : Real.exp (-s) < T) :
    Continuous (slicePotential (S := S) (K := K) z s) := by
  have hsT : 0 < T - (T - Real.exp (-s)) := by linarith [Real.exp_pos (-s)]
  have h := sec08_continuous_terminalKernelPotential (S := S) (K := K) z
    (T - Real.exp (-s)) hd hsT
  simpa only [slicePotential] using h

local instance sec08SliceMeasureProb (z : TerminalKernel S K) (s : ℝ) :
    IsProbabilityMeasure (sliceMeasure (S := S) (K := K) z s) := by
  unfold sliceMeasure
  infer_instance

/-! ## Measurability of maximal connected subsets -/

/-- A maximal connected subset of an open set is a connected component of that
open set, hence is Borel in a Borel space. -/
lemma sec08_measurableSet_connectedComponentIn_of_isOpen
    {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    {s : Set α} (hs : IsOpen s) (x : α) :
    MeasurableSet (connectedComponentIn s x) := by
  classical
  by_cases hx : x ∈ s
  · rw [connectedComponentIn_eq_image hx]
    have hC : IsClosed (connectedComponent (⟨x, hx⟩ : s)) := isClosed_connectedComponent
    rcases isClosed_induced_iff.mp hC with ⟨K, hK, hCK⟩
    have himg : (Subtype.val : s → α) '' connectedComponent (⟨x, hx⟩ : s) = s ∩ K := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z.2, by simpa [← hCK] using hz⟩
      · rintro ⟨hys, hyK⟩
        refine ⟨⟨y, hys⟩, ?_, rfl⟩
        rw [← hCK]
        simpa using hyK
    rw [himg]
    exact hs.measurableSet.inter hK.measurableSet
  · rw [connectedComponentIn_eq_empty hx]
    exact MeasurableSet.empty

omit [CompleteSpace E] [IsManifold I 1 M] in
/-- Every `IsMomentComponent` is measurable: it is a maximal connected subset of
the open sublevel set, hence a connected component of it. -/
lemma sec08_isMomentComponent_measurable (z : TerminalKernel S K) (s c₁ c₂ : ℝ)
    (hopen : IsOpen (momentSublevel (S := S) (K := K) z s c₂))
    {U : Set M} (hU : IsMomentComponent (S := S) (K := K) z s c₁ c₂ U) :
    MeasurableSet U := by
  classical
  obtain ⟨x, hxU⟩ := hU.1.1
  have hUeq : U = connectedComponentIn (momentSublevel (S := S) (K := K) z s c₂) x := by
    apply le_antisymm
    · exact hU.1.2.subset_connectedComponentIn hxU hU.2.1
    · have hcomp_conn :
          IsConnected (connectedComponentIn (momentSublevel (S := S) (K := K) z s c₂) x) :=
        isConnected_connectedComponentIn_iff.mpr (hU.2.1 hxU)
      have hsub := connectedComponentIn_subset (momentSublevel (S := S) (K := K) z s c₂) x
      have hmass : (1 / 2 : ℝ) <
          (sliceMeasure (S := S) (K := K) z s
            (connectedComponentIn (momentSublevel (S := S) (K := K) z s c₂) x)).toReal :=
        lt_of_lt_of_le hU.2.2.1
          (ENNReal.toReal_mono (measure_ne_top (sliceMeasure (S := S) (K := K) z s) _)
            (measure_mono (hU.1.2.subset_connectedComponentIn hxU hU.2.1)))
      exact le_of_eq (hU.2.2.2 _ (hU.1.2.subset_connectedComponentIn hxU hU.2.1)
        hcomp_conn hsub hmass)
  rw [hUeq]
  exact sec08_measurableSet_connectedComponentIn_of_isOpen hopen x

omit [CompleteSpace E] [IsManifold I 1 M] in
/-- Two `IsMomentComponent`s coincide: they are connected components of the same
open sublevel set, and two disjoint components cannot both carry more than half
of a probability measure.  This proves the uniqueness half of
`lem:moment-domain` from existence alone. -/
lemma sec08_isMomentComponent_unique (z : TerminalKernel S K) (s c₁ c₂ : ℝ)
    (hopen : IsOpen (momentSublevel (S := S) (K := K) z s c₂))
    {U V : Set M}
    (hU : IsMomentComponent (S := S) (K := K) z s c₁ c₂ U)
    (hV : IsMomentComponent (S := S) (K := K) z s c₁ c₂ V) : U = V := by
  classical
  have hmaxU : ∀ W : Set M, U ⊆ W → IsConnected W →
      W ⊆ momentSublevel (S := S) (K := K) z s c₂ → W = U := by
    intro W hUW hW hWs
    exact hU.2.2.2 W hUW hW hWs (lt_of_lt_of_le hU.2.2.1
      (ENNReal.toReal_mono (measure_ne_top (sliceMeasure (S := S) (K := K) z s) _)
        (measure_mono hUW)))
  have hmaxV : ∀ W : Set M, V ⊆ W → IsConnected W →
      W ⊆ momentSublevel (S := S) (K := K) z s c₂ → W = V := by
    intro W hVW hW hWs
    exact hV.2.2.2 W hVW hW hWs (lt_of_lt_of_le hV.2.2.1
      (ENNReal.toReal_mono (measure_ne_top (sliceMeasure (S := S) (K := K) z s) _)
        (measure_mono hVW)))
  by_cases hinter : (U ∩ V).Nonempty
  · have hUV : IsConnected (U ∪ V) := IsConnected.union hinter hU.1 hV.1
    have hsub : U ∪ V ⊆ momentSublevel (S := S) (K := K) z s c₂ :=
      Set.union_subset hU.2.1 hV.2.1
    have h1 : U ∪ V = U := hmaxU _ (Set.subset_union_left) hUV hsub
    have hVU : V ⊆ U := by
      intro x hx
      rw [← h1]
      exact Set.mem_union_right U hx
    exact hmaxV U hVU hU.1 hU.2.1
  · have hdisj : Disjoint U V := by
      rw [Set.disjoint_left]
      intro x hxU hxV
      exact hinter ⟨x, hxU, hxV⟩
    have hmeasU := sec08_isMomentComponent_measurable (S := S) (K := K) z s c₁ c₂
      hopen hU
    have hmeasV := sec08_isMomentComponent_measurable (S := S) (K := K) z s c₁ c₂
      hopen hV
    have hadd : (sliceMeasure (S := S) (K := K) z s (U ∪ V)).toReal =
        (sliceMeasure (S := S) (K := K) z s U).toReal +
          (sliceMeasure (S := S) (K := K) z s V).toReal := by
      rw [measure_union hdisj hmeasV,
        ENNReal.toReal_add
          (measure_ne_top (sliceMeasure (S := S) (K := K) z s) _)
          (measure_ne_top (sliceMeasure (S := S) (K := K) z s) _)]
    have hle : (sliceMeasure (S := S) (K := K) z s (U ∪ V)).toReal ≤ 1 := by
      have h := ENNReal.toReal_mono
        (measure_ne_top (sliceMeasure (S := S) (K := K) z s) _)
        (measure_mono (Set.subset_univ (U ∪ V)))
      simpa using h
    linarith [hU.2.2.1, hV.2.2.1]

omit [CompleteSpace E] [IsManifold I 1 M] in
/-- If the whole compact manifold lies below the level `c₂ log s`, the whole
manifold is the distinguished component: it is connected, has probability one
and is maximal. -/
lemma sec08_isMomentComponent_univ (z : TerminalKernel S K) (s c₁ c₂ : ℝ)
    (h : ∀ y : M, slicePotential (S := S) (K := K) z s y < c₂ * Real.log s) :
    IsMomentComponent (S := S) (K := K) z s c₁ c₂ Set.univ := by
  refine ⟨isConnected_univ, ?_, ?_, ?_⟩
  · intro y _
    exact h y
  · rw [MeasureTheory.measure_univ]
    norm_num
  · intro V hUV _ _ _
    exact eq_univ_of_univ_subset hUV

/-! ## `lem:moment-domain`: uniqueness (partial) -/

/-! The existence proof via a uniform upper bound on `slicePotential` was
withdrawn: on the actual heat kernel the potential grows like `d²/(4τ)` at
points away from the centre, so no uniform upper bound on all of `M` holds.
Only the uniqueness half is retained below; the existence half requires the
fixed separating chart of `the project notes` B4.3. -/

/-! ## Blocked targets

`lem:static-cylinder-projection` and `lem:moment-two-estimates` are not
reduced in this module.  The exact missing APIs are listed in `the project notes`.
-/

/-! ## Sharp instantaneous gradient -/

/-- `prop:sharp-instant-gradient` from the slice PDE input of the ported
development (nonnegativity, `-D' = 2 I`, the projection/cubic bounds, and
`D, I → 0`).  The ODE integration and all constants are proved. -/
theorem propSharpInstantGradientStatement_of
    (hPDE : ∀ (z : TerminalKernel S K) (G : CylDeckGroup.{u}),
      IsClosedRicciFlowHeatKernel (S := S) (K := K) →
      HasSmoothDensity (S := S) (K := K) z →
      HasCylindricalTangentAtAllScales (S := S) (K := K) G z →
      Sec08SharpGradientSlicePDEInput (S := S) (K := K) z G) :
    PropSharpInstantGradientStatement (I := I) (M := M) (T := T) (hT := hT)
      (S := S) (K := K) :=
  propSharpInstantGradient_of_sec07Inputs (S := S) (K := K) hPDE

/-! ## Integrated slow defect -/

/-- `prop:integrated-slow-defect` from the localized-variation input of the
ported development (the slice ODE, the `L²` expansion, the cutoff error and the
slow-branch rates).  The improper-integral estimate is proved. -/
theorem propIntegratedSlowDefectStatement_of
    (hvar : ∀ (z : TerminalKernel S K) (G : CylDeckGroup.{u}),
      IsClosedRicciFlowHeatKernel (S := S) (K := K) →
      HasSmoothDensity (S := S) (K := K) z →
      HasCylindricalTangentAtAllScales (S := S) (K := K) G z →
      Sec08SlowLocalizedVariationInput (S := S) (K := K) z G) :
    PropIntegratedSlowDefectStatement (I := I) (M := M) (T := T) (hT := hT)
      (S := S) (K := K) :=
  propIntegratedSlowDefect_of_variationInput (S := S) (K := K) hvar

/-! ## The proper dichotomy -/

/-- `thm:proper-dichotomy` from the ported `Sec08DichotomyPDEInputs`: the
Riccati dichotomy, both branch asymptotics, the fast chart growth and the
`E²/log s → 16` limit are derived in the ported development. -/
theorem thmProperDichotomyStatement_of
    (hPDE : ∀ (c₁ c₂ : ℝ), 2 < c₁ → c₁ < c₂ → c₂ < 3 →
      ∀ (z : TerminalKernel S K) (G : CylDeckGroup.{u}),
        IsClosedRicciFlowHeatKernel (S := S) (K := K) →
        HasSmoothDensity (S := S) (K := K) z →
        HasCylindricalTangentAtAllScales (S := S) (K := K) G z →
        Sec08DichotomyPDEInputs (S := S) (K := K) z G c₁ c₂) :
    ThmProperDichotomyStatement (I := I) (M := M) (T := T) (hT := hT)
      (S := S) (K := K) :=
  thmProperDichotomy_of_pdeInputs (S := S) (K := K) hPDE

end GenericTypeI
