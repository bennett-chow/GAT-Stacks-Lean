module

public import GenericTypeI.Statements.Appendices
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.LocalPullback
public import DifferentialGeometry.Topology.Covering.DeckDiffeomorph
public import DifferentialGeometry.Topology.Manifold.OpenEmbedding
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Covering

/-!
# Appendix D: orbit invariance and the unrolling double cover

This file audits and partly proves the four non-AIK results of Appendix D of
`paper/generic-type-i.tex`:
`prop:orbit` (lines 28209--28215), `prop:terminal-deck-entropy` (lines 28438--28595),
`lem:unrolling-cover` (lines 28598--28612), and the open uniform-rate assertion at
`unmarked-rate` (lines 28809--28850).

The file contains (i) the fidelity audit as docstrings and fixed statement predicates,
(ii) unconditional measure-theoretic content: the exact additive shift of terminal Nash entropy
under a measure-preserving pullback with a constant potential shift, and the resulting transfer
of the rapid and slow entropy-deficit rates, and (iii) the covering pullback construction, the
Riemannian volume pushforward formula, and a formal inconsistency theorem for the pointwise
lifted-heat-kernel encoding used in the statement layer.

## Status

**BLOCKED.**  The required analytic and algebraic-topology inputs (Type II uniqueness,
Gaussian-tail/orbit separation, mod-two characteristic classes, three-dimensional shrinker
classification) are not formalized in Mathlib/DGprod, and the packet forbids unapproved
black boxes.  This file therefore does **not** prove any of the four packet results:
`PropOrbitStatement`, `PropTerminalDeckEntropyStatement`, `LemUnrollingCoverStatement`, and
`UnmarkedRateStatement`.  It contains genuine supporting theorems (entropy-shift algebra,
covering pullback and deck isometry, volume pushforward, fibre cardinality, flow restart and
time shift) and explicit statements of the missing inputs.  `UnmarkedRateStatement` is left
open, in accordance with `paper/generic-type-i.tex:28843` and the project brief item (b).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace GenericTypeI

open MeasureTheory
open scoped ENNReal

/-! ## The measure-theoretic core of the entropy shift -/

/-- If `ν = π_* μ` for probability measures and `f' = f ∘ π + c`, then the `f'`-integral against
`μ` is the `f`-integral against `ν` plus `c`. This is the exact computation behind the entropy
shift `N_{z̃} = N_z + log d` in `prop:terminal-deck-entropy` and `lem:unrolling-cover`: the
potential of an invariant lifted kernel differs from the pulled-back base potential by `log d`,
while the probability measures are related by pushforward. -/
theorem integral_add_const_of_probabilityMeasure_map
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : ProbabilityMeasure Ω) (ν : ProbabilityMeasure Ω') (π : Ω → Ω')
    (hπ : AEMeasurable π (μ : Measure Ω))
    (hmap : (ν : Measure Ω') = Measure.map π (μ : Measure Ω))
    (f : Ω' → ℝ) (c : ℝ)
    (hf : Integrable f (ν : Measure Ω')) :
    (∫ y, (f (π y) + c) ∂(μ : Measure Ω)) =
      (∫ y, f y ∂(ν : Measure Ω')) + c := by
  have hf' : Integrable f (Measure.map π (μ : Measure Ω)) := by
    rw [← hmap]
    exact hf
  have hcomp : Integrable (fun y => f (π y)) (μ : Measure Ω) :=
    hf'.comp_aemeasurable hπ
  have hmass : (μ : Measure Ω).real Set.univ = 1 := by simp
  rw [integral_add hcomp (integrable_const c), integral_const, hmass, one_smul]
  congr 1
  rw [hmap]
  exact (integral_map hπ hf'.aestronglyMeasurable).symm

end GenericTypeI

namespace GenericTypeI

universe u

open MeasureTheory
open Filter
open DifferentialGeometry
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open scoped Topology Manifold ContDiff ENNReal

section TerminalNashShift

variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold AmbModel ∞ M] [IsManifold AmbModel 1 M]
  [CompactSpace M] [T2Space M] [ConnectedSpace M] [SigmaCompactSpace M]
variable {Mt : Type u} [TopologicalSpace Mt]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Mt]
  [IsManifold AmbModel ∞ Mt] [IsManifold AmbModel 1 Mt]
  [CompactSpace Mt] [T2Space Mt] [ConnectedSpace Mt]

local instance appDOrbitLocalInst1 : MeasurableSpace Mt :=
  GenericTypeI.instMeasurableSpace_genericTypeI
local instance appDOrbitLocalInst2 : BorelSpace Mt := ⟨rfl⟩
local instance appDOrbitLocalInst3 : MeasurableSpace M :=
  GenericTypeI.instMeasurableSpace_genericTypeI
local instance appDOrbitLocalInst4 : BorelSpace M := ⟨rfl⟩

omit [IsManifold AmbModel 1 M] [IsManifold AmbModel 1 Mt] in
/-- **Exact Nash-entropy shift.** If the downstairs terminal measures are the pushforwards of
the upstairs ones and the upstairs potential is the pulled-back downstairs potential plus a
constant `c`, then the pointed Nash entropies differ by exactly `c`.

This is the computation in the proof of `prop:terminal-deck-entropy`
(`paper/generic-type-i.tex`, line 28464: "The differential entropies of the `k_i` agree because
deck maps are isometries") and in `lem:unrolling-cover` (c)
(`paper/generic-type-i.tex`, line 28604: `f_{z̃} = π^* f_z + log 2`). -/
theorem terminalNashEntropy_eq_add_of_pushforward_potential
    {T : ℝ} {hT : 0 < T}
    {S : SolutionOn (I := AmbModel) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {St : SolutionOn (I := AmbModel) (M := Mt) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ} {Kt : Mt → ℝ → Mt → ℝ → ℝ}
    {z : TerminalKernel (S := S) (K := K)} {zt : TerminalKernel (S := St) (K := Kt)}
    (π : Mt → M) (hπ : Measurable π) (c : ℝ)
    (hpush : ∀ s : Set.Ico 0 T,
      (z.measure s : Measure M) =
        Measure.map π ((zt.measure s : ProbabilityMeasure Mt) : Measure Mt))
    (hpot : ∀ s : Set.Ico 0 T, ∀ y : Mt,
      terminalKernelPotential (S := St) (K := Kt) zt s.1 y =
        terminalKernelPotential (S := S) (K := K) z s.1 (π y) + c)
    (hint : ∀ s : Set.Ico 0 T,
      Integrable (terminalKernelPotential (S := S) (K := K) z s.1) (z.measure s : Measure M)) :
    ∀ θ ∈ Set.Ioo 0 T,
      terminalNashEntropy (S := St) (K := Kt) zt θ =
        terminalNashEntropy (S := S) (K := K) z θ + c := by
  intro θ hθ
  have hτ : 0 < θ ∧ θ ≤ T := ⟨hθ.1, hθ.2.le⟩
  have hs : T - θ ∈ Set.Ico 0 T := ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  rw [terminalNashEntropy, dite_eq_left hτ, terminalNashEntropy, dite_eq_left hτ]
  have hpoint : ∀ y : Mt,
      terminalKernelPotential (S := St) (K := Kt) zt (T - θ) y =
        terminalKernelPotential (S := S) (K := K) z (T - θ) (π y) + c :=
    hpot ⟨T - θ, hs⟩
  simp_rw [hpoint]
  rw [integral_add_const_of_probabilityMeasure_map
    (zt.measure ⟨T - θ, hs⟩) (z.measure ⟨T - θ, hs⟩) π hπ.aemeasurable
    (hpush ⟨T - θ, hs⟩) (terminalKernelPotential (S := S) (K := K) z (T - θ)) c
    (hint ⟨T - θ, hs⟩)]
  ring

omit [IsManifold AmbModel 1 M] [IsManifold AmbModel 1 Mt] in
/-- If the upstairs Nash entropy is the downstairs one plus `c` at every positive remaining time,
and the downstairs entropy has a limit `L` at duration zero, then the two limiting entropies
differ by exactly `c`. -/
theorem terminalEntropyLimit_eq_add_of_tendsto
    {T : ℝ} {hT : 0 < T}
    {S : SolutionOn (I := AmbModel) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {St : SolutionOn (I := AmbModel) (M := Mt) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ} {Kt : Mt → ℝ → Mt → ℝ → ℝ}
    {z : TerminalKernel (S := S) (K := K)} {zt : TerminalKernel (S := St) (K := Kt)}
    {c L : ℝ}
    (hshift : ∀ θ ∈ Set.Ioo 0 T,
      terminalNashEntropy (S := St) (K := Kt) zt θ =
        terminalNashEntropy (S := S) (K := K) z θ + c)
    (hlim : Tendsto (fun θ => terminalNashEntropy (S := S) (K := K) z θ)
      (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    terminalEntropyLimit (S := St) (K := Kt) zt = L + c ∧
      terminalEntropyLimit (S := S) (K := K) z = L := by
  have hev : ∀ᶠ θ in 𝓝[>] (0 : ℝ), θ ∈ Set.Ioo 0 T :=
    Ioo_mem_nhdsGT hT
  have hlimt : Tendsto (fun θ => terminalNashEntropy (S := St) (K := Kt) zt θ)
      (𝓝[>] (0 : ℝ)) (𝓝 (L + c)) := by
    refine (hlim.add_const c).congr' ?_
    filter_upwards [hev] with θ hθ
    exact (hshift θ hθ).symm
  constructor
  · rw [terminalEntropyLimit, hlimt.limUnder_eq]
  · rw [terminalEntropyLimit, hlim.limUnder_eq]

omit [IsManifold AmbModel 1 M] [IsManifold AmbModel 1 Mt] in
/-- If the limiting entropies differ by `c` and the `W`-entropies at every logarithmic scale
differ by `c`, then the entropy deficits are equal at every scale. This is the exact mechanism
by which the entropy deficit `D` in `lem:unrolling-cover` (c) is unchanged by unrolling
(`paper/generic-type-i.tex`, line 28606). -/
theorem entropyDeficit_eq_of_limit_add_and_W_add
    {T : ℝ} {hT : 0 < T}
    {S : SolutionOn (I := AmbModel) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {St : SolutionOn (I := AmbModel) (M := Mt) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ} {Kt : Mt → ℝ → Mt → ℝ → ℝ}
    {z : TerminalKernel (S := S) (K := K)} {zt : TerminalKernel (S := St) (K := Kt)}
    {c : ℝ}
    (hlim : terminalEntropyLimit (S := St) (K := Kt) zt =
      terminalEntropyLimit (S := S) (K := K) z + c)
    (hW : ∀ s : ℝ, terminalWEntropy (S := St) (K := Kt) zt (Real.exp (-s)) =
      terminalWEntropy (S := S) (K := K) z (Real.exp (-s)) + c) :
    ∀ s : ℝ, entropyDeficit (S := St) (K := Kt) zt s =
      entropyDeficit (S := S) (K := K) z s := by
  intro s
  unfold entropyDeficit entropyDeficitWith
  rw [hlim, hW s]
  ring

omit [IsManifold AmbModel 1 M] [IsManifold AmbModel 1 Mt] in
/-- The rapid-decay predicate is invariant under pointwise equality of entropy deficits. -/
theorem hasRapidDeficitDecay_congr
    {T : ℝ} {hT : 0 < T}
    {S : SolutionOn (I := AmbModel) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ}
    {z z' : TerminalKernel (S := S) (K := K)}
    (h : ∀ s : ℝ, entropyDeficit (S := S) (K := K) z s =
      entropyDeficit (S := S) (K := K) z' s) :
    HasRapidDeficitDecay (S := S) (K := K) z ↔
      HasRapidDeficitDecay (S := S) (K := K) z' := by
  constructor
  · rintro ⟨c, C, S0, hc, hC, hS0, hb⟩
    refine ⟨c, C, S0, hc, hC, hS0, fun s hs => ?_⟩
    rw [← h s]
    exact hb s hs
  · rintro ⟨c, C, S0, hc, hC, hS0, hb⟩
    refine ⟨c, C, S0, hc, hC, hS0, fun s hs => ?_⟩
    rw [h s]
    exact hb s hs

omit [IsManifold AmbModel 1 M] [IsManifold AmbModel 1 Mt] in
/-- The slow-expansion predicate is invariant under pointwise equality of entropy deficits. -/
theorem hasSlowDeficitExpansion_congr
    {T : ℝ} {hT : 0 < T}
    {S : SolutionOn (I := AmbModel) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ}
    {z z' : TerminalKernel (S := S) (K := K)}
    (h : ∀ s : ℝ, entropyDeficit (S := S) (K := K) z s =
      entropyDeficit (S := S) (K := K) z' s) :
    HasSlowDeficitExpansion (S := S) (K := K) z ↔
      HasSlowDeficitExpansion (S := S) (K := K) z' := by
  constructor
  · rintro ⟨C, η, S0, hC, hη, hS0, hb⟩
    refine ⟨C, η, S0, hC, hη, hS0, fun s hs => ?_⟩
    rw [← h s]
    exact hb s hs
  · rintro ⟨C, η, S0, hC, hη, hS0, hb⟩
    refine ⟨C, η, S0, hC, hη, hS0, fun s hs => ?_⟩
    rw [h s]
    exact hb s hs

omit [IsManifold AmbModel 1 M] [IsManifold AmbModel 1 Mt] in
/-- Cross-space form of `hasRapidDeficitDecay_congr`: the rapid-decay predicate transfers
between a base flow and a covering flow whenever the entropy deficits agree pointwise. -/
theorem hasRapidDeficitDecay_congr_cross
    {T : ℝ} {hT : 0 < T}
    {S : SolutionOn (I := AmbModel) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {St : SolutionOn (I := AmbModel) (M := Mt) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ} {Kt : Mt → ℝ → Mt → ℝ → ℝ}
    {z : TerminalKernel (S := S) (K := K)} {zt : TerminalKernel (S := St) (K := Kt)}
    (h : ∀ s : ℝ, entropyDeficit (S := St) (K := Kt) zt s =
      entropyDeficit (S := S) (K := K) z s) :
    HasRapidDeficitDecay (S := St) (K := Kt) zt ↔
      HasRapidDeficitDecay (S := S) (K := K) z := by
  constructor
  · rintro ⟨c, C, S0, hc, hC, hS0, hb⟩
    refine ⟨c, C, S0, hc, hC, hS0, fun s hs => ?_⟩
    rw [← h s]
    exact hb s hs
  · rintro ⟨c, C, S0, hc, hC, hS0, hb⟩
    refine ⟨c, C, S0, hc, hC, hS0, fun s hs => ?_⟩
    rw [h s]
    exact hb s hs

omit [IsManifold AmbModel 1 M] [IsManifold AmbModel 1 Mt] in
/-- Cross-space form of `hasSlowDeficitExpansion`. -/
theorem hasSlowDeficitExpansion_congr_cross
    {T : ℝ} {hT : 0 < T}
    {S : SolutionOn (I := AmbModel) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {St : SolutionOn (I := AmbModel) (M := Mt) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ} {Kt : Mt → ℝ → Mt → ℝ → ℝ}
    {z : TerminalKernel (S := S) (K := K)} {zt : TerminalKernel (S := St) (K := Kt)}
    (h : ∀ s : ℝ, entropyDeficit (S := St) (K := Kt) zt s =
      entropyDeficit (S := S) (K := K) z s) :
    HasSlowDeficitExpansion (S := St) (K := Kt) zt ↔
      HasSlowDeficitExpansion (S := S) (K := K) z := by
  constructor
  · rintro ⟨C, η, S0, hC, hη, hS0, hb⟩
    refine ⟨C, η, S0, hC, hη, hS0, fun s hs => ?_⟩
    rw [← h s]
    exact hb s hs
  · rintro ⟨C, η, S0, hC, hη, hS0, hb⟩
    refine ⟨C, η, S0, hC, hη, hS0, fun s hs => ?_⟩
    rw [h s]
    exact hb s hs

/-- **The exact case `H = G`, from the potential shift.**  This is the non-circular form of
`terminalDeckEntropy_Htop_zero_of_nash_shift`: instead of assuming the Nash-entropy shift, it
assumes the manuscript's potential identity `f_{z̃} = π^* f_z + log |G|` and the pushforward of
terminal measures, and derives the exact zero difference
`N_{z̃}(θ) - log |H| - N_z(θ) = 0`. -/
theorem terminalDeckEntropy_Htop_zero_of_potential
    (D : TerminalDeckEntropyData (M := M) Mt)
    (hH : D.H = ⊤)
    (hpot : ∀ s : Set.Ico 0 D.T, ∀ y : Mt,
      terminalKernelPotential (S := D.St) (K := D.Kt) D.zt s.1 y =
        terminalKernelPotential (S := D.S) (K := D.K) D.z s.1 (D.π y) +
          Real.log (@Fintype.card (coveringDeckGroup D.π) D.finiteDeck))
    (hint : ∀ s : Set.Ico 0 D.T,
      Integrable (terminalKernelPotential (S := D.S) (K := D.K) D.z s.1)
        (D.z.measure s : Measure M)) :
    ∀ θ ∈ Set.Ioo 0 D.T,
      terminalNashEntropy (S := D.St) (K := D.Kt) D.zt θ -
        Real.log (@Fintype.card D.H D.finiteH) -
        terminalNashEntropy (S := D.S) (K := D.K) D.z θ = 0 := by
  have hpush : ∀ s : Set.Ico 0 D.T,
      (D.z.measure s : Measure M) =
        Measure.map D.π ((D.zt.measure s : ProbabilityMeasure Mt) : Measure Mt) := by
    intro s
    rw [D.pushforward s]
    rfl
  have hN := terminalNashEntropy_eq_add_of_pushforward_potential
    (S := D.S) (St := D.St) (K := D.K) (Kt := D.Kt) (z := D.z) (zt := D.zt)
    D.π D.smoothPi.continuous.measurable
    (Real.log (@Fintype.card (coveringDeckGroup D.π) D.finiteDeck)) hpush hpot hint
  have hcard : @Fintype.card D.H D.finiteH =
      @Fintype.card (coveringDeckGroup D.π) D.finiteDeck := by
    let e : D.H ≃ coveringDeckGroup D.π :=
      (MulEquiv.subgroupCongr hH).toEquiv.trans
        (Subgroup.topEquiv (G := coveringDeckGroup D.π)).toEquiv
    exact @Fintype.card_congr D.H (coveringDeckGroup D.π) D.finiteH D.finiteDeck e
  intro θ hθ
  rw [hN θ hθ, hcard]
  ring

/-- **Potential shift from a deck-orbit density relation.**  If the upstairs terminal density
is `1/d` times the pullback of the downstairs density, then the Perelman potentials differ by
exactly `log d`.  This is the density-level form of the paper's "pulling back the potential"
argument (`paper/generic-type-i.tex`, lines 28460--28466 and 28604). -/
theorem terminalKernelPotential_eq_add_log_of_density
    (D : TerminalDeckEntropyData (M := M) Mt)
    (hdens : ∀ s : Set.Ico 0 D.T, ∀ y : Mt,
      terminalKernelDensity (S := D.St) (K := D.Kt) D.zt s.1 y =
        (1 / (@Fintype.card (coveringDeckGroup D.π) D.finiteDeck : ℝ)) *
          terminalKernelDensity (S := D.S) (K := D.K) D.z s.1 (D.π y)) :
    ∀ s : Set.Ico 0 D.T, ∀ y : Mt,
      terminalKernelPotential (S := D.St) (K := D.Kt) D.zt s.1 y =
        terminalKernelPotential (S := D.S) (K := D.K) D.z s.1 (D.π y) +
          Real.log (@Fintype.card (coveringDeckGroup D.π) D.finiteDeck) := by
  intro s y
  let d : ℕ := @Fintype.card (coveringDeckGroup D.π) D.finiteDeck
  have hd : (0 : ℝ) < d := by
    exact_mod_cast @Fintype.card_pos (coveringDeckGroup D.π) D.finiteDeck ⟨1⟩
  have hA : 0 < terminalKernelDensity (S := D.S) (K := D.K) D.z s.1 (D.π y) :=
    terminalKernelDensity_pos D.z (D.density_z s.1 s.2) (D.π y)
  have hP : 0 < DifferentialGeometry.RicciFlow.Entropy.perelmanDensityPrefactor 3
      (D.T - s.1) :=
    DifferentialGeometry.RicciFlow.Entropy.prefactor_pos 3 (by linarith [s.2.2])
  simp only [terminalKernelPotential,
    DifferentialGeometry.RicciFlow.Entropy.perelmanPotential]
  rw [hdens s y]
  have h1 : (1 / (d : ℝ) * terminalKernelDensity (S := D.S) (K := D.K) D.z s.1 (D.π y)) /
      DifferentialGeometry.RicciFlow.Entropy.perelmanDensityPrefactor 3 (D.T - s.1) =
      (terminalKernelDensity (S := D.S) (K := D.K) D.z s.1 (D.π y) /
        DifferentialGeometry.RicciFlow.Entropy.perelmanDensityPrefactor 3 (D.T - s.1)) *
        (1 / (d : ℝ)) := by
    field_simp [hd.ne', hP.ne']
  rw [h1, Real.log_mul (div_ne_zero hA.ne' hP.ne') (by positivity), Real.log_div hA.ne' hP.ne',
    one_div, Real.log_inv]
  ring

/-- **The exact case `H = G` from the deck-orbit density relation.**  This composes the
density-to-potential computation with the non-circular `H = ⊤` theorem.  The only remaining
analytic input is integrability of the downstairs potential. -/
theorem terminalDeckEntropy_Htop_zero_of_density
    (D : TerminalDeckEntropyData (M := M) Mt)
    (hH : D.H = ⊤)
    (hdens : ∀ s : Set.Ico 0 D.T, ∀ y : Mt,
      terminalKernelDensity (S := D.St) (K := D.Kt) D.zt s.1 y =
        (1 / (@Fintype.card (coveringDeckGroup D.π) D.finiteDeck : ℝ)) *
          terminalKernelDensity (S := D.S) (K := D.K) D.z s.1 (D.π y))
    (hint : ∀ s : Set.Ico 0 D.T,
      Integrable (terminalKernelPotential (S := D.S) (K := D.K) D.z s.1)
        (D.z.measure s : Measure M)) :
    ∀ θ ∈ Set.Ioo 0 D.T,
      terminalNashEntropy (S := D.St) (K := D.Kt) D.zt θ -
        Real.log (@Fintype.card D.H D.finiteH) -
        terminalNashEntropy (S := D.S) (K := D.K) D.z θ = 0 :=
  terminalDeckEntropy_Htop_zero_of_potential D hH
    (terminalKernelPotential_eq_add_log_of_density D hdens) hint

end TerminalNashShift

end GenericTypeI

namespace GenericTypeI

universe u

open MeasureTheory
open DifferentialGeometry
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open scoped Topology Manifold ContDiff ENNReal

section CoveringPullback

variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold AmbModel ∞ M] [IsManifold AmbModel 1 M] [T2Space M]
variable {Mt : Type u} [TopologicalSpace Mt]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Mt]
  [IsManifold AmbModel ∞ Mt] [IsManifold AmbModel 1 Mt] [T2Space Mt]

/-- The metric pulled back along a local diffeomorphism `π : M̃ → M`. For the unrolling
double cover of `lem:unrolling-cover` the map `π` is a smooth covering map, hence a local
diffeomorphism; this is the metric called "the lifted metric" in
`paper/generic-type-i.tex`, line 28440. -/
def coveringPullbackMetric (g : SmoothRiemannianMetric AmbModel M)
    (π : Mt → M) (hπ : IsLocalDiffeomorph AmbModel AmbModel ∞ π) :
    SmoothRiemannianMetric AmbModel Mt :=
  localPullMetric g π hπ

omit [IsManifold AmbModel 1 M] [T2Space M] [IsManifold AmbModel 1 Mt] in
/-- Pointwise formula for the pulled-back metric. -/
theorem coveringPullbackMetric_inner (g : SmoothRiemannianMetric AmbModel M)
    (π : Mt → M) (hπ : IsLocalDiffeomorph AmbModel AmbModel ∞ π)
    (x : Mt) (v w : TangentSpace AmbModel x) :
    (coveringPullbackMetric g π hπ).inner x v w =
      g.inner (π x) (mfderiv AmbModel AmbModel π x v)
        (mfderiv AmbModel AmbModel π x w) :=
  localPullMetric_inner g π hπ x v w

/-- The Ricci flow pulled back along a local diffeomorphism. -/
def coveringPullbackFlow {T : ℝ} {hT : 0 < T}
    (S : SolutionOn (I := AmbModel) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (π : Mt → M) (hπ : IsLocalDiffeomorph AmbModel AmbModel ∞ π) :
    SolutionOn (I := AmbModel) (M := Mt) (RealTimeInterval.closedOpen 0 T hT) :=
  S.localPullback π hπ

omit [IsManifold AmbModel 1 M] [T2Space M] [IsManifold AmbModel 1 Mt] in
/-- The metric family of the pulled-back flow is the pointwise pulled-back metric. -/
@[simp]
theorem coveringPullbackFlow_metric {T : ℝ} {hT : 0 < T}
    (S : SolutionOn (I := AmbModel) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (π : Mt → M) (hπ : IsLocalDiffeomorph AmbModel AmbModel ∞ π) (t : ℝ) :
    (coveringPullbackFlow S π hπ).base.metric t =
      coveringPullbackMetric (S.base.metric t) π hπ := by
  simp [coveringPullbackFlow, coveringPullbackMetric]

omit [IsManifold AmbModel 1 M] [T2Space M] in
/-- The pulled-back flow satisfies the covering-pullback metric relation
`IsCoveringPullbackMetric` of the statement layer. This is exactly the metric half of the data
`UnrollingCoverData.metric_lift` in `GenericTypeI/Statements/Appendices.lean`. -/
theorem isCoveringPullbackMetric_localPullback {T : ℝ} {hT : 0 < T}
    (S : SolutionOn (I := AmbModel) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (π : Mt → M) (hπ : IsLocalDiffeomorph AmbModel AmbModel ∞ π) :
    IsCoveringPullbackMetric (M := M) π S (coveringPullbackFlow S π hπ) := by
  intro t _ x v w
  rw [coveringPullbackFlow_metric, coveringPullbackMetric_inner]

omit [IsManifold AmbModel 1 Mt] in
/-- `Diffeomorph.pullbackMetric` agrees with `localPullMetric` along the same diffeomorphism. -/
theorem pullbackMetric_eq_localPullMetric_of_diffeomorph
    (g : SmoothRiemannianMetric AmbModel Mt)
    (τ : Mt ≃ₘ⟮AmbModel, AmbModel⟯ Mt) :
    Diffeomorph.pullbackMetric g τ = localPullMetric g τ τ.isLocalDiffeomorph := by
  rw [← DifferentialGeometry.Diffeomorph.pullbackMetricCross_eq_pullbackMetric,
    DifferentialGeometry.Diffeomorph.pullbackMetricCross_eq_localPullMetric]

omit [IsManifold AmbModel 1 M] [T2Space M] [IsManifold AmbModel 1 Mt] in
/-- The pulled-back metric is invariant under every deck transformation. -/
theorem coveringPullbackMetric_deck_local_isometry
    (g : SmoothRiemannianMetric AmbModel M)
    (π : Mt → M) (hπ : IsLocalDiffeomorph AmbModel AmbModel ∞ π)
    (γ : coveringDeckGroup π) :
    localPullMetric (coveringPullbackMetric g π hπ)
        (⇑(coveringDeckGroupDiffeomorph hπ γ))
        (coveringDeckGroupDiffeomorph hπ γ).isLocalDiffeomorph =
      coveringPullbackMetric g π hπ := by
  rw [← pullbackMetric_eq_localPullMetric_of_diffeomorph]
  exact coveringDeckGroup_isometry hπ rfl γ (coveringDeckGroupDiffeomorph hπ γ) (fun x => rfl)

omit [IsManifold AmbModel 1 M] [T2Space M] [IsManifold AmbModel 1 Mt] in
/-- The metric family of the pulled-back flow is invariant under deck transformations. -/
theorem coveringPullbackFlow_deck_metric
    {T : ℝ} {hT : 0 < T}
    (S : SolutionOn (I := AmbModel) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (π : Mt → M) (hπ : IsLocalDiffeomorph AmbModel AmbModel ∞ π)
    (γ : coveringDeckGroup π) (t : ℝ) :
    ((coveringPullbackFlow S π hπ).localPullback
        (⇑(coveringDeckGroupDiffeomorph hπ γ))
        (coveringDeckGroupDiffeomorph hπ γ).isLocalDiffeomorph).base.metric t =
      (coveringPullbackFlow S π hπ).base.metric t := by
  rw [SolutionOn.localPullback_metric, coveringPullbackFlow_metric]
  exact coveringPullbackMetric_deck_local_isometry (S.base.metric t) π hπ γ

omit [IsManifold AmbModel 1 M] [T2Space M] in
/-- The Riemann curvature norm of a pulled-back metric is invariant under deck
transformations. -/
theorem normSq0S_metricRm04At_coveringPullbackMetric_deck
    (g : SmoothRiemannianMetric AmbModel M)
    (π : Mt → M) (hπ : IsLocalDiffeomorph AmbModel AmbModel ∞ π)
    (γ : coveringDeckGroup π) (x : Mt) :
    Tensor0SBundle.normSq0S (I := AmbModel) (M := Mt)
        (coveringPullbackMetric g π hπ) (γ • x) 4
        (metricRm04At (coveringPullbackMetric g π hπ) (γ • x)) =
      Tensor0SBundle.normSq0S (I := AmbModel) (M := Mt)
        (coveringPullbackMetric g π hπ) x 4
        (metricRm04At (coveringPullbackMetric g π hπ) x) := by
  simp only [← coveringDeckGroupDiffeomorph_apply hπ γ x]
  rw [← normSq0S_metricRm04At_localPullMetric (coveringPullbackMetric g π hπ)
    (⇑(coveringDeckGroupDiffeomorph hπ γ))
    (coveringDeckGroupDiffeomorph hπ γ).isLocalDiffeomorph x]
  rw [coveringPullbackMetric_deck_local_isometry]

/-- A heat kernel is deck-invariant when it is unchanged by applying the same deck
transformation to both spatial arguments.  This is the heat-kernel input used in
`prop:terminal-deck-entropy`; it is stated explicitly because uniqueness of the heat kernel is not
needed to formulate it. -/
def IsDeckInvariantHeatKernel (π : Mt → M) (Kt : Mt → ℝ → Mt → ℝ → ℝ) : Prop :=
  ∀ (γ : coveringDeckGroup π) (x y : Mt) (s t : ℝ),
    Kt (γ • x) s (γ • y) t = Kt x s y t

end CoveringPullback

end GenericTypeI

namespace GenericTypeI

universe u

open DifferentialGeometry
open DifferentialGeometry.RicciFlow
open scoped Topology Manifold ContDiff ENNReal

section StatementAudit

variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold AmbModel ∞ M]

/-- One-sided smoothness of a family of metrics in the parameter, on a prescribed parameter set.
`SmoothMetricFamily` (`GenericTypeI/Statements/Appendices.lean`, line 85) asks for `ContDiff` on
all of `ℝ`; the paper's `prop:orbit` says "a smooth one-sided family"
(`paper/generic-type-i.tex`, line 28212), i.e. smoothness on `[0, ε)`. This predicate records
the literal one-sided reading. -/
def SmoothMetricFamilyOn (g : ℝ → SmoothRiemannianMetric AmbModel M) (s : Set ℝ) : Prop :=
  ∀ (x : M) (v w : TangentSpace AmbModel x),
    ContDiffOn ℝ ∞ (fun r => (g r).inner x v w) s

/-- The conclusion of `prop:orbit` with the one-sided smoothness of the manuscript. This is the
faithful replacement for `PropOrbitStatement`; the only change is
`SmoothMetricFamily g` (two-sided `ContDiff` on `ℝ`) to
`SmoothMetricFamilyOn g (Set.Ico 0 ε)`. -/
def PropOrbitStatementFixed : Prop :=
  ∀ (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold AmbModel ∞ M] [IsManifold AmbModel 1 M]
    [CompactSpace M] [T2Space M] [ConnectedSpace M]
    (g0 : SmoothRiemannianMetric AmbModel M),
    HasBryantBlowUp g0 →
      ∃ (ε : ℝ) (g : ℝ → SmoothRiemannianMetric AmbModel M),
        0 < ε ∧ ε ≤ (maximalTime g0).toReal ∧ g 0 = g0 ∧
        SmoothMetricFamilyOn g (Set.Ico 0 ε) ∧
        (∀ r ∈ Set.Ico 0 ε,
          HasSameBryantBlowUpAfterRescaling (M := M) g0 (g r) ∧
            maximalTime (g r) = maximalTime g0) ∧
        (∀ r ∈ Set.Ico 0 ε, ∀ s ∈ Set.Ico 0 ε, r ≠ s →
          ¬ AreIsometricMetrics (M := M) (g r) (g s) ∧
            ∀ (c : ℝ) (hc : 0 < c),
              ¬ AreIsometricMetrics (M := M) (g r) (scaleMetric c hc (g s)))

/-- The correct lifted-heat-kernel relation for a finite regular covering. The downstairs heat
kernel is the sum of the deck translates of the upstairs heat kernel:
`K(π x, s; π y, t) = Σ_{γ ∈ Γ} K̃(γ • x, s; y, t)`.

This is **not** the pointwise identity `K̃(x,s;y,t) = K(π x,s;π y,t)` encoded by
`IsLiftedHeatKernel` (`GenericTypeI/Statements/Appendices.lean`, line 968). For a nontrivial
finite cover the pointwise identity would make the upstairs initial condition the sum of the
delta masses over a fibre, not the single delta mass required by `IsHeatKernel`. -/
def IsFiberSumLiftedHeatKernel {Mt : Type u} [TopologicalSpace Mt]
    (π : Mt → M) [Fintype (coveringDeckGroup π)]
    (K : M → ℝ → M → ℝ → ℝ) (Kt : Mt → ℝ → Mt → ℝ → ℝ) : Prop :=
  ∀ (x : Mt) (s : ℝ) (y : Mt) (t : ℝ),
    K (π x) s (π y) t = ∑ γ : coveringDeckGroup π, Kt (γ • x) s y t

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold AmbModel ∞ M] in
/-- Sanity check for the fibre-sum kernel relation: on a one-sheeted cover the fibre sum has a
single term, so the relation reduces to the pointwise pullback identity. -/
theorem IsFiberSumLiftedHeatKernel.apply_of_subsingleton
    {Mt : Type u} [TopologicalSpace Mt]
    {π : Mt → M} [Fintype (coveringDeckGroup π)] [Subsingleton (coveringDeckGroup π)]
    {K : M → ℝ → M → ℝ → ℝ} {Kt : Mt → ℝ → Mt → ℝ → ℝ}
    (h : IsFiberSumLiftedHeatKernel (M := M) π K Kt)
    (x : Mt) (s : ℝ) (y : Mt) (t : ℝ) :
    K (π x) s (π y) t = Kt x s y t := by
  rw [h x s y t, Fintype.sum_subsingleton (fun γ => Kt (γ • x) s y t) 1]
  simp

end StatementAudit

end GenericTypeI

namespace GenericTypeI

universe u

open MeasureTheory
open DifferentialGeometry
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open scoped Topology Manifold ContDiff ENNReal

section CoveringVolume

variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold AmbModel ∞ M] [IsManifold AmbModel 1 M]
  [CompactSpace M] [T2Space M] [ConnectedSpace M] [SigmaCompactSpace M]
variable {Mt : Type u} [TopologicalSpace Mt]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Mt]
  [IsManifold AmbModel ∞ Mt] [IsManifold AmbModel 1 Mt]
  [CompactSpace Mt] [T2Space Mt] [ConnectedSpace Mt] [SigmaCompactSpace Mt]

local instance appDOrbitLocalInst5 : MeasurableSpace M :=
  GenericTypeI.instMeasurableSpace_genericTypeI
local instance appDOrbitLocalInst6 : BorelSpace M := ⟨rfl⟩
local instance appDOrbitLocalInst7 : MeasurableSpace Mt :=
  GenericTypeI.instMeasurableSpace_genericTypeI
local instance appDOrbitLocalInst8 : BorelSpace Mt := ⟨rfl⟩

omit [IsManifold AmbModel 1 M] [CompactSpace M] [ConnectedSpace M]
  [IsManifold AmbModel 1 Mt] [CompactSpace Mt] [ConnectedSpace Mt] in
/-- The Riemannian volume of a finite covering, pulled back along a local isometry, is `d` times
the downstairs volume. This is the measure-theoretic input behind the density relation
`k_{z̃} = (1/d) π^* k_z` in the proof of `prop:terminal-deck-entropy`
(`paper/generic-type-i.tex`, line 28460) and behind the invariance of the unrolled terminal
kernel in `lem:unrolling-cover`. It is DG's
`riemannianVolumeMeasure_map_eq_natCast_smul_of_localPullMetric`, specialized to a pulled-back
metric. -/
theorem map_coveringPullbackMetric_volume
    (g : SmoothRiemannianMetric AmbModel M)
    (π : Mt → M) (hπ : IsLocalDiffeomorph AmbModel AmbModel ∞ π)
    (k : ℕ) (hcard : ∀ y : M, {x : Mt | π x = y}.encard = (k : ℕ∞)) :
    Measure.map π
        (riemannianVolumeMeasure (I := AmbModel) (M := Mt)
          (coveringPullbackMetric g π hπ)) =
      (k : ENNReal) • riemannianVolumeMeasure (I := AmbModel) (M := M) g :=
  riemannianVolumeMeasure_map_eq_natCast_smul_of_localPullMetric
    (I := AmbModel) (M := Mt) (N := M)
    (coveringPullbackMetric g π hπ) g hπ rfl k hcard

omit [CompactSpace M] [CompactSpace Mt] [ConnectedSpace M] [ConnectedSpace Mt] in
/-- **The pointwise lifted-heat-kernel relation is inconsistent with a nontrivial finite
cover.** If `Kt` is a heat kernel on the cover, `K` a heat kernel downstairs, and
`Kt(x,s;y,t) = K(πx,s;πy,t)` pointwise, then the upstairs heat kernel at time `t` has total mass
equal to the fibre cardinality `2` (by the volume pushforward formula and the downstairs unit
mass), while its initial condition as `t ↘ 0` forces total mass `1`. This is the formal reason
why `IsLiftedHeatKernel` (`GenericTypeI/Statements/Appendices.lean`, line 968) is not the
correct encoding of a lifted heat kernel: the correct relation is the fibre sum
`IsFiberSumLiftedHeatKernel`. -/
theorem false_of_pointwise_liftedHeatKernel
    {T : ℝ} {hT : 0 < T}
    {S : SolutionOn (I := AmbModel) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {St : SolutionOn (I := AmbModel) (M := Mt) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ} {Kt : Mt → ℝ → Mt → ℝ → ℝ}
    (hS : IsClosedRicciFlowHeatKernel (S := S) (K := K))
    (hSt : IsClosedRicciFlowHeatKernel (S := St) (K := Kt))
    (π : Mt → M) (hπ : IsLocalDiffeomorph AmbModel AmbModel ∞ π)
    (hmetric : ∀ t ∈ Set.Ico 0 T,
      St.base.metric t = coveringPullbackMetric (S.base.metric t) π hπ)
    (hlift : IsLiftedHeatKernel (M := M) π K Kt)
    (hcard : ∀ y : M, {x : Mt | π x = y}.encard = (2 : ℕ∞))
    (t : ℝ) (ht : t ∈ Set.Ico 0 T) (ht0 : 0 < t) (x0 : Mt) : False := by
  let y : M := π x0
  have h0 : (0 : ℝ) ∈ Set.Ico 0 T := Set.mem_Ico.mpr ⟨le_rfl, hT⟩
  have hUnit : IsHeatKernelUnitMass (S := S) (K := K) := hS.2.2.2.2.2.1
  have hUnitSt : IsHeatKernelUnitMass (S := St) (K := Kt) := hSt.2.2.2.2.2.1
  have hK : IsHeatKernel (S := S) (K := K) := hS.2.2.1
  have hvol : Measure.map π
      (riemannianVolumeMeasure (I := AmbModel) (M := Mt) (St.base.metric 0)) =
      (2 : ENNReal) • riemannianVolumeMeasure (I := AmbModel) (M := M) (S.base.metric 0) := by
    rw [hmetric 0 h0]
    exact map_coveringPullbackMetric_volume (M := M) (Mt := Mt)
      (S.base.metric 0) π hπ 2 hcard
  have hIntSt : (∫ y', Kt x0 t y' 0
      ∂riemannianVolumeMeasure (I := AmbModel) (M := Mt) (St.base.metric 0)) = 1 :=
    hUnitSt x0 t ht 0 h0 ht0
  have hIntSt2 : (∫ y', Kt x0 t y' 0
      ∂riemannianVolumeMeasure (I := AmbModel) (M := Mt) (St.base.metric 0)) = 2 := by
    have hmeas : AEStronglyMeasurable (fun z => K (π x0) t z 0)
        (Measure.map π
          (riemannianVolumeMeasure (I := AmbModel) (M := Mt) (St.base.metric 0))) :=
      ((hK.sliceSmooth_right (π x0) t ht 0 h0 ht0).continuous).aestronglyMeasurable
    calc
      (∫ y', Kt x0 t y' 0
          ∂riemannianVolumeMeasure (I := AmbModel) (M := Mt) (St.base.metric 0))
          = ∫ y', K (π x0) t (π y') 0
              ∂riemannianVolumeMeasure (I := AmbModel) (M := Mt) (St.base.metric 0) := by
            rw [show (fun y' => Kt x0 t y' 0) = fun y' => K (π x0) t (π y') 0 from
              funext fun y' => hlift x0 t y' 0]
      _ = ∫ z, K (π x0) t z 0
            ∂Measure.map π
              (riemannianVolumeMeasure (I := AmbModel) (M := Mt) (St.base.metric 0)) := by
            exact (integral_map hπ.contMDiff.continuous.measurable.aemeasurable hmeas).symm
      _ = ∫ z, K (π x0) t z 0
            ∂((2 : ENNReal) •
              riemannianVolumeMeasure (I := AmbModel) (M := M) (S.base.metric 0)) := by
            rw [hvol]
      _ = 2 * ∫ z, K (π x0) t z 0
            ∂riemannianVolumeMeasure (I := AmbModel) (M := M) (S.base.metric 0) := by
            rw [integral_smul_measure]
            norm_num
      _ = 2 := by
            rw [hUnit (π x0) t ht 0 h0 ht0]
            norm_num
  have h12 : (1 : ℝ) = 2 := hIntSt.symm.trans hIntSt2
  norm_num at h12

omit [SigmaCompactSpace Mt] in
omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold AmbModel ∞ M]
  [IsManifold AmbModel 1 M] [CompactSpace M] [SigmaCompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Mt] [IsManifold AmbModel ∞ Mt]
  [IsManifold AmbModel 1 Mt] [T2Space Mt] in
/-- **Fibre cardinality of a regular finite cover.**  Every fibre is in equivariant bijection
with the deck group, so its `encard` is the deck-group cardinality. -/
theorem regularCover_fiber_encard_eq_card_deck
    (π : Mt → M) (hcover : IsCoveringMap π) (hreg : IsRegularCover (M := M) π)
    (fDeck : Fintype (coveringDeckGroup π)) (y : M) :
    {x : Mt | π x = y}.encard =
      (@Fintype.card (coveringDeckGroup π) fDeck : ℕ∞) := by
  have hloc : IsLocalHomeomorph π := hcover.isLocalHomeomorph
  have hopen : IsOpen (Set.range π) := hloc.isOpenMap.isOpen_range
  have hclosed : IsClosed (Set.range π) := (isCompact_range hcover.continuous).isClosed
  have hne : (Set.range π).Nonempty := by
    obtain ⟨x⟩ := (ConnectedSpace.toNonempty : Nonempty Mt)
    exact ⟨π x, x, rfl⟩
  have hrange : Set.range π = Set.univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ hne
  have hsurj : Function.Surjective π := Set.range_eq_univ.mp hrange
  obtain ⟨x0, hx0⟩ := hsurj y
  let e : coveringDeckGroup π → {x : Mt // π x = y} := fun γ =>
    ⟨γ • x0, by rw [coveringDeckGroup_map γ x0, hx0]⟩
  have hinj : Function.Injective e := by
    intro γ δ h
    have hval : γ • x0 = δ • x0 := congrArg Subtype.val h
    have h' : (δ⁻¹ * γ) • x0 = x0 := by
      have := congrArg (fun x : Mt => δ⁻¹ • x) hval
      simpa [mul_smul] using this
    have h1 : δ⁻¹ * γ = 1 :=
      coveringDeckGroup_eq_one_of_apply_eq hcover (δ⁻¹ * γ) x0 h'
    calc
      γ = δ * (δ⁻¹ * γ) := by group
      _ = δ * 1 := by rw [h1]
      _ = δ := mul_one δ
  have hsurj_e : Function.Surjective e := by
    rintro ⟨x, hx⟩
    obtain ⟨γ, hγ⟩ := hreg.2 x0 x (by rw [hx0, hx])
    exact ⟨γ, Subtype.ext hγ⟩
  let ee : coveringDeckGroup π ≃ {x : Mt // π x = y} :=
    Equiv.ofBijective e ⟨hinj, hsurj_e⟩
  let fFiber : Fintype {x : Mt | π x = y} :=
    @Fintype.ofEquiv {x : Mt | π x = y} (coveringDeckGroup π) fDeck ee
  have hcard : @Fintype.card {x : Mt | π x = y} fFiber =
      @Fintype.card (coveringDeckGroup π) fDeck := by
    rw [← @Fintype.card_congr (coveringDeckGroup π) {x : Mt | π x = y} fDeck fFiber ee]
  calc
    {x : Mt | π x = y}.encard =
        ({x : Mt | π x = y}.toFinset.card : ℕ∞) :=
      @Set.encard_eq_coe_toFinset_card Mt {x : Mt | π x = y} fFiber
    _ = (@Fintype.card {x : Mt | π x = y} fFiber : ℕ∞) := by
      rw [@Set.toFinset_card Mt {x : Mt | π x = y} fFiber]
    _ = (@Fintype.card (coveringDeckGroup π) fDeck : ℕ∞) := by rw [hcard]

omit [CompactSpace M] [ConnectedSpace M] [CompactSpace Mt] [ConnectedSpace Mt] in
/-- **Mass contradiction for a `k`-sheeted cover.**  The pointwise lifted-kernel identity forces
the upstairs initial mass to be both `1` and `k`, for any `k ≥ 2`. -/
theorem false_of_pointwise_liftedHeatKernel_card
    {T : ℝ} {hT : 0 < T}
    {S : SolutionOn (I := AmbModel) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {St : SolutionOn (I := AmbModel) (M := Mt) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ} {Kt : Mt → ℝ → Mt → ℝ → ℝ}
    (hS : IsClosedRicciFlowHeatKernel (S := S) (K := K))
    (hSt : IsClosedRicciFlowHeatKernel (S := St) (K := Kt))
    (π : Mt → M) (hπ : IsLocalDiffeomorph AmbModel AmbModel ∞ π)
    (hmetric : ∀ t ∈ Set.Ico 0 T,
      St.base.metric t = coveringPullbackMetric (S.base.metric t) π hπ)
    (hlift : IsLiftedHeatKernel (M := M) π K Kt)
    (k : ℕ) (hk : 2 ≤ k)
    (hcard : ∀ y : M, {x : Mt | π x = y}.encard = (k : ℕ∞))
    (t : ℝ) (ht : t ∈ Set.Ico 0 T) (ht0 : 0 < t) (x0 : Mt) : False := by
  let y : M := π x0
  have h0 : (0 : ℝ) ∈ Set.Ico 0 T := Set.mem_Ico.mpr ⟨le_rfl, hT⟩
  have hUnit : IsHeatKernelUnitMass (S := S) (K := K) := hS.2.2.2.2.2.1
  have hUnitSt : IsHeatKernelUnitMass (S := St) (K := Kt) := hSt.2.2.2.2.2.1
  have hK : IsHeatKernel (S := S) (K := K) := hS.2.2.1
  have hvol : Measure.map π
      (riemannianVolumeMeasure (I := AmbModel) (M := Mt) (St.base.metric 0)) =
      (k : ENNReal) • riemannianVolumeMeasure (I := AmbModel) (M := M) (S.base.metric 0) := by
    rw [hmetric 0 h0]
    exact map_coveringPullbackMetric_volume (M := M) (Mt := Mt)
      (S.base.metric 0) π hπ k hcard
  have hIntSt : (∫ y', Kt x0 t y' 0
      ∂riemannianVolumeMeasure (I := AmbModel) (M := Mt) (St.base.metric 0)) = 1 :=
    hUnitSt x0 t ht 0 h0 ht0
  have hIntStk : (∫ y', Kt x0 t y' 0
      ∂riemannianVolumeMeasure (I := AmbModel) (M := Mt) (St.base.metric 0)) = k := by
    have hmeas : AEStronglyMeasurable (fun z => K (π x0) t z 0)
        (Measure.map π
          (riemannianVolumeMeasure (I := AmbModel) (M := Mt) (St.base.metric 0))) :=
      ((hK.sliceSmooth_right (π x0) t ht 0 h0 ht0).continuous).aestronglyMeasurable
    calc
      (∫ y', Kt x0 t y' 0
          ∂riemannianVolumeMeasure (I := AmbModel) (M := Mt) (St.base.metric 0))
          = ∫ y', K (π x0) t (π y') 0
              ∂riemannianVolumeMeasure (I := AmbModel) (M := Mt) (St.base.metric 0) := by
            rw [show (fun y' => Kt x0 t y' 0) = fun y' => K (π x0) t (π y') 0 from
              funext fun y' => hlift x0 t y' 0]
      _ = ∫ z, K (π x0) t z 0
            ∂Measure.map π
              (riemannianVolumeMeasure (I := AmbModel) (M := Mt) (St.base.metric 0)) := by
            exact (integral_map hπ.contMDiff.continuous.measurable.aemeasurable hmeas).symm
      _ = ∫ z, K (π x0) t z 0
            ∂((k : ENNReal) •
              riemannianVolumeMeasure (I := AmbModel) (M := M) (S.base.metric 0)) := by
            rw [hvol]
      _ = (k : ℝ) * ∫ z, K (π x0) t z 0
            ∂riemannianVolumeMeasure (I := AmbModel) (M := M) (S.base.metric 0) := by
            rw [integral_smul_measure]
            norm_num
      _ = (k : ℝ) := by
            rw [hUnit (π x0) t ht 0 h0 ht0]
            norm_num
  have h1k : (1 : ℝ) = (k : ℝ) := hIntSt.symm.trans hIntStk
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  linarith

omit [SigmaCompactSpace Mt] in
/-- **The fibre of the unrolling double cover has two points.**  For a regular two-sheeted
cover, every fibre is in equivariant bijection with the deck group: choose `x₀` over `y`, map
`γ` to `γ • x₀`, use freeness (`coveringDeckGroup_eq_one_of_apply_eq`) for injectivity and
regularity for surjectivity.  This supplies the fibre-cardinality hypothesis used in the
pointwise lifted-kernel contradiction. -/
theorem unrollingCover_fiber_encard_eq_two
    (D : UnrollingCoverData (M := M) Mt) (y : M) :
    {x : Mt | D.π x = y}.encard = (2 : ℕ∞) := by
  have hloc : IsLocalHomeomorph D.π := D.isCovering.isLocalHomeomorph
  have hopen : IsOpen (Set.range D.π) := hloc.isOpenMap.isOpen_range
  have hclosed : IsClosed (Set.range D.π) :=
    (isCompact_range D.isCovering.continuous).isClosed
  have hne : (Set.range D.π).Nonempty := by
    obtain ⟨x⟩ := (ConnectedSpace.toNonempty : Nonempty Mt)
    exact ⟨D.π x, x, rfl⟩
  have hrange : Set.range D.π = Set.univ :=
    IsClopen.eq_univ ⟨hclosed, hopen⟩ hne
  have hsurj : Function.Surjective D.π := Set.range_eq_univ.mp hrange
  obtain ⟨x0, hx0⟩ := hsurj y
  let e : coveringDeckGroup D.π → {x : Mt // D.π x = y} := fun γ =>
    ⟨γ • x0, by
      rw [coveringDeckGroup_map γ x0, hx0]⟩
  have hinj : Function.Injective e := by
    intro γ δ h
    have hval : γ • x0 = δ • x0 := congrArg Subtype.val h
    have h' : (δ⁻¹ * γ) • x0 = x0 := by
      have := congrArg (fun x : Mt => δ⁻¹ • x) hval
      simpa [mul_smul] using this
    have h1 : δ⁻¹ * γ = 1 :=
      coveringDeckGroup_eq_one_of_apply_eq D.isCovering (δ⁻¹ * γ) x0 h'
    calc
      γ = δ * (δ⁻¹ * γ) := by group
      _ = δ * 1 := by rw [h1]
      _ = δ := mul_one δ
  have hsurj_e : Function.Surjective e := by
    rintro ⟨x, hx⟩
    obtain ⟨γ, hγ⟩ := D.regular.2 x0 x (by rw [hx0, hx])
    exact ⟨γ, Subtype.ext hγ⟩
  let ee : coveringDeckGroup D.π ≃ {x : Mt // D.π x = y} :=
    Equiv.ofBijective e ⟨hinj, hsurj_e⟩
  let fDeck : Fintype (coveringDeckGroup D.π) := D.finiteDeck
  let fFiber : Fintype {x : Mt | D.π x = y} :=
    @Fintype.ofEquiv {x : Mt | D.π x = y} (coveringDeckGroup D.π) fDeck ee
  have hcard : @Fintype.card {x : Mt | D.π x = y} fFiber = 2 := by
    rw [← @Fintype.card_congr (coveringDeckGroup D.π) {x : Mt | D.π x = y}
      fDeck fFiber ee]
    exact D.twoSheet
  calc
    {x : Mt | D.π x = y}.encard =
        ({x : Mt | D.π x = y}.toFinset.card : ℕ∞) :=
      @Set.encard_eq_coe_toFinset_card Mt {x : Mt | D.π x = y} fFiber
    _ = (@Fintype.card {x : Mt | D.π x = y} fFiber : ℕ∞) := by
      rw [@Set.toFinset_card Mt {x : Mt | D.π x = y} fFiber]
    _ = (2 : ℕ∞) := by rw [hcard]; norm_num

omit [SigmaCompactSpace Mt] in
/-- **Conditional inconsistency of `UnrollingCoverData`.**  This is the intermediate form of
`not_unrollingCoverData`.  The local-diffeomorphism bridge is supplied by
`isLocalDiffeomorph_of_unrollingCoverData` (derived from `metric_lift`), so the unconditional
This theorem below no longer needs this extra hypothesis.  This version is retained because it
isolates the role of the bridge in the argument. -/
theorem not_unrollingCoverData_of_localDiffeomorph
    (D : UnrollingCoverData (M := M) Mt)
    (hπ : IsLocalDiffeomorph AmbModel AmbModel ∞ D.π) : False := by
  have hmetric : ∀ t ∈ Set.Ico 0 D.T,
      D.St.base.metric t = coveringPullbackMetric (D.S.base.metric t) D.π hπ := by
    intro t ht
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [D.metric_lift t ht x v w, coveringPullbackMetric_inner]
  exact false_of_pointwise_liftedHeatKernel D.hS D.hSt D.π hπ hmetric D.kernel_lift
    (unrollingCover_fiber_encard_eq_two D)
    (D.T / 2) ⟨by linarith [D.hT], by linarith [D.hT]⟩ (by linarith [D.hT])
    (Classical.arbitrary Mt)

omit [IsManifold AmbModel 1 M] [CompactSpace M] [T2Space M] [ConnectedSpace M]
  [SigmaCompactSpace M] [CompactSpace Mt] [T2Space Mt] [ConnectedSpace Mt]
  [SigmaCompactSpace Mt] in
/-- Positive-definiteness of the upstairs metric forces `mfderiv π` to be injective, using the
covering-pullback metric identity at time `0`. -/
theorem injective_mfderiv_of_isCoveringPullbackMetric
    {T : ℝ} {hT : 0 < T}
    {S : SolutionOn (I := AmbModel) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {St : SolutionOn (I := AmbModel) (M := Mt) (RealTimeInterval.closedOpen 0 T hT)}
    (π : Mt → M) (h : IsCoveringPullbackMetric (M := M) π S St) :
    ∀ x : Mt, Function.Injective (mfderiv AmbModel AmbModel π x) := by
  intro x v w hvw
  have h0 : (St.base.metric 0).inner x (v - w) (v - w) = 0 := by
    have hlift := h 0 ⟨le_rfl, hT⟩ x (v - w) (v - w)
    have hzero : mfderiv AmbModel AmbModel π x (v - w) = 0 := by
      rw [map_sub, hvw, sub_self]
    rw [hzero] at hlift
    simpa using hlift
  by_contra hne
  have hpos : 0 < (St.base.metric 0).inner x (v - w) (v - w) :=
    (St.base.metric 0).pos x (v - w) (sub_ne_zero.mpr hne)
  exact hpos.ne' h0

omit [SigmaCompactSpace Mt] in
/-- The covering map of an `UnrollingCoverData` is a smooth local diffeomorphism, derived from
its own `metric_lift` field (no extra hypothesis). -/
theorem isLocalDiffeomorph_of_unrollingCoverData
    (D : UnrollingCoverData (M := M) Mt) :
    IsLocalDiffeomorph AmbModel AmbModel ∞ D.π :=
  DifferentialGeometry.Topology.Manifold.isLocalDiffeomorph_of_injective_mfderiv D.π D.smoothPi
    (injective_mfderiv_of_isCoveringPullbackMetric D.π D.metric_lift) rfl

omit [SigmaCompactSpace Mt] in
/-- **The literal `UnrollingCoverData` is inconsistent.**  This is unconditional: it uses only
the data fields `smoothPi`, `isCovering`, `metric_lift`, `kernel_lift`, and the two heat-kernel
structures.  The pointwise `IsLiftedHeatKernel` relation cannot hold over a connected two-sheeted
cover. -/
theorem not_unrollingCoverData (D : UnrollingCoverData (M := M) Mt) : False :=
  not_unrollingCoverData_of_localDiffeomorph D (isLocalDiffeomorph_of_unrollingCoverData D)



omit [SigmaCompactSpace Mt] in
/-- **Nontrivial `TerminalDeckEntropyData` is inconsistent.**  If the deck group has more than
one element, the pointwise `IsLiftedHeatKernel` field forces the same mass contradiction as in
`false_of_pointwise_liftedHeatKernel_card`.  The degree-one case is not covered. -/
theorem not_terminalDeckEntropyData_of_nontrivial
    (D : TerminalDeckEntropyData (M := M) Mt)
    (h : 1 < @Fintype.card (coveringDeckGroup D.π) D.finiteDeck) : False := by
  let k : ℕ := @Fintype.card (coveringDeckGroup D.π) D.finiteDeck
  have hk : 2 ≤ k := h
  have hπ : IsLocalDiffeomorph AmbModel AmbModel ∞ D.π :=
    DifferentialGeometry.Topology.Manifold.isLocalDiffeomorph_of_injective_mfderiv
      D.π D.smoothPi (injective_mfderiv_of_isCoveringPullbackMetric D.π D.metric_lift) rfl
  have hmetric : ∀ t ∈ Set.Ico 0 D.T,
      D.St.base.metric t = coveringPullbackMetric (D.S.base.metric t) D.π hπ := by
    intro t ht
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [D.metric_lift t ht x v w, coveringPullbackMetric_inner]
  have hcard : ∀ y : M, {x : Mt | D.π x = y}.encard = (k : ℕ∞) :=
    regularCover_fiber_encard_eq_card_deck D.π D.isCovering D.regular D.finiteDeck
  exact false_of_pointwise_liftedHeatKernel_card D.hS D.hSt D.π hπ hmetric D.kernel_lift
    k hk hcard (D.T / 2) ⟨by linarith [D.hT], by linarith [D.hT]⟩
    (by linarith [D.hT]) (Classical.arbitrary Mt)

/-- **The literal `LemUnrollingCoverStatement` is vacuously true.**  This follows by `False.elim`
from `not_unrollingCoverData`: the literal `UnrollingCoverData` is inconsistent because of the
pointwise `IsLiftedHeatKernel` field.  This is **not** the paper's lemma; it is recorded only to
make the vacuity explicit.  A faithful `LemUnrollingCoverStatementFixed` over corrected data is
still missing. -/
theorem lemUnrollingCoverStatement_vacuous :
    LemUnrollingCoverStatement := by
  intro M _ _ _ _ _ _ _ Mt _ _ _ _ _ _ _ D
  exact False.elim (not_unrollingCoverData D)

end CoveringVolume



open DifferentialGeometry
open DifferentialGeometry.RicciFlow
open scoped Topology Manifold ContDiff ENNReal

section ParabolicOrbit

/-- `scaleMetric 1` is the identity on metrics. -/
theorem scaleMetric_one_eq {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold AmbModel ∞ M] [IsManifold AmbModel 1 M] [CompactSpace M] [T2Space M]
    (g : SmoothRiemannianMetric AmbModel M) :
    scaleMetric (1 : ℝ) (by norm_num) g = g := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [scaleMetric_inner]
  norm_num

/-- `scaleMetric` depends only on the value of the scale, not on the proof of positivity. -/
theorem scaleMetric_congr {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold AmbModel ∞ M] [IsManifold AmbModel 1 M] [CompactSpace M] [T2Space M]
    {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c') (h : c = c')
    (g : SmoothRiemannianMetric AmbModel M) :
    scaleMetric c hc g = scaleMetric c' hc' g := by
  subst h
  rfl

/-- The parabolic rescaling family of `prop:orbit`:
`g_r = c_r g(r)`, `c_r = T/(T-r)`, truncated by `g0` at and beyond `T`. -/
noncomputable def parabolicRescaleFamily {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold AmbModel ∞ M] [IsManifold AmbModel 1 M] [CompactSpace M] [T2Space M]
    (g0 : SmoothRiemannianMetric AmbModel M) (T : ℝ) (hT : 0 < T) (r : ℝ) :
    SmoothRiemannianMetric AmbModel M :=
  if h : r < T then
    scaleMetric (T / (T - r)) (div_pos hT (sub_pos.mpr h)) (maximalFlowMetric g0 r)
  else g0

/-- Smoothness of the maximal-flow metric family on `[0, ε)` is a named analytic input.  It is
not the conclusion of `prop:orbit`: it is the time-regularity of the maximal flow, which the
paper obtains from smooth dependence of the flow on time. -/
def MaximalFlowFamilySmooth {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold AmbModel ∞ M] [IsManifold AmbModel 1 M] [CompactSpace M] [T2Space M]
    (g0 : SmoothRiemannianMetric AmbModel M) (ε : ℝ) : Prop :=
  SmoothMetricFamilyOn (fun r => maximalFlowMetric g0 r) (Set.Ico 0 ε)

/-- The parabolic rescaling family is one-sided smooth on `[0, ε)` as soon as the underlying
maximal-flow metric family is.  This proves the scalar-multiplication and truncation step of the
smoothness clause of `prop:orbit`; the remaining input is `MaximalFlowFamilySmooth`. -/
theorem smoothMetricFamilyOn_parabolicRescaleFamily {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold AmbModel ∞ M] [IsManifold AmbModel 1 M] [CompactSpace M] [T2Space M]
    (g0 : SmoothRiemannianMetric AmbModel M) (T : ℝ) (hT : 0 < T)
    (ε : ℝ) (hεT : ε ≤ T) (h : MaximalFlowFamilySmooth g0 ε) :
    SmoothMetricFamilyOn (parabolicRescaleFamily g0 T hT) (Set.Ico 0 ε) := by
  intro x v w
  have hc : ContDiffOn ℝ ∞ (fun r : ℝ => T / (T - r)) (Set.Ico 0 ε) := by
    refine ContDiffOn.div contDiffOn_const (contDiffOn_const.sub contDiffOn_id) ?_
    intro r hr
    exact sub_ne_zero.mpr (ne_of_gt (lt_of_lt_of_le hr.2 hεT))
  have hm : ContDiffOn ℝ ∞
      (fun r : ℝ => (maximalFlowMetric g0 r).inner x v w) (Set.Ico 0 ε) :=
    h x v w
  refine (hc.mul hm).congr ?_
  intro r hr
  unfold parabolicRescaleFamily
  rw [dite_eq_left (lt_of_lt_of_le hr.2 hεT), scaleMetric_inner]

/-- At `r = 0` the parabolic rescaling family is the original metric. -/
theorem parabolicRescaleFamily_zero {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold AmbModel ∞ M] [IsManifold AmbModel 1 M] [CompactSpace M] [T2Space M]
    (g0 : SmoothRiemannianMetric AmbModel M) (T : ℝ) (hT : 0 < T) :
    parabolicRescaleFamily g0 T hT 0 = g0 := by
  unfold parabolicRescaleFamily
  rw [dite_eq_left hT, maximalFlowMetric_zero]
  convert scaleMetric_one_eq g0 using 2
  rw [sub_zero, div_self hT.ne']

end ParabolicOrbit



open MeasureTheory
open Filter
open DifferentialGeometry
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open scoped Topology Manifold ContDiff ENNReal

section UnrollingFixed

variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold AmbModel ∞ M] [IsManifold AmbModel 1 M]
  [CompactSpace M] [T2Space M] [ConnectedSpace M] [SigmaCompactSpace M]
variable {Mt : Type u} [TopologicalSpace Mt]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Mt]
  [IsManifold AmbModel ∞ Mt] [IsManifold AmbModel 1 Mt]
  [CompactSpace Mt] [T2Space Mt] [ConnectedSpace Mt]

local instance appDOrbitLocalInst9 : MeasurableSpace Mt :=
  GenericTypeI.instMeasurableSpace_genericTypeI
local instance appDOrbitLocalInst10 : BorelSpace Mt := ⟨rfl⟩
local instance appDOrbitLocalInst11 : MeasurableSpace M :=
  GenericTypeI.instMeasurableSpace_genericTypeI
local instance appDOrbitLocalInst12 : BorelSpace M := ⟨rfl⟩

/-- The data of `lem:unrolling-cover` with the erroneous pointwise `IsLiftedHeatKernel` field
replaced by the correct fibre-sum relation.  All other fields are as in
`UnrollingCoverData`. -/
structure UnrollingCoverDataFixed (Mt : Type u) [TopologicalSpace Mt]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Mt]
    [IsManifold AmbModel ∞ Mt] [IsManifold AmbModel 1 Mt]
    [CompactSpace Mt] [T2Space Mt] [ConnectedSpace Mt] where
  T : ℝ
  hT : 0 < T
  S : SolutionOn (I := AmbModel) (M := M) (RealTimeInterval.closedOpen 0 T hT)
  maximalTime_eq : maximalTime (S.base.metric 0) = ENNReal.ofReal T
  K : M → ℝ → M → ℝ → ℝ
  hS : IsClosedRicciFlowHeatKernel (I := AmbModel) (M := M) (S := S) (K := K)
  z : TerminalKernel (S := S) (K := K)
  degreeTwoTangent : HasDegreeTwoCylindricalTangent (M := M) z
  π : Mt → M
  smoothPi : ContMDiff AmbModel AmbModel ∞ π
  isCovering : IsCoveringMap π
  regular : IsRegularCover (M := M) π
  finiteDeck : Fintype (coveringDeckGroup π)
  twoSheet : @Fintype.card (coveringDeckGroup π) finiteDeck = 2
  productOver : ∀ y : M, ∃ U : Set M, U ∈ 𝓝 y ∧ IsProductDoubleCoverOver (M := M) π U
  St : SolutionOn (I := AmbModel) (M := Mt) (RealTimeInterval.closedOpen 0 T hT)
  maximalTime_eq_t : maximalTime (St.base.metric 0) = ENNReal.ofReal T
  metric_lift : IsCoveringPullbackMetric (M := M) π S St
  Kt : Mt → ℝ → Mt → ℝ → ℝ
  fiberSumKernel : IsFiberSumLiftedHeatKernel (M := M) π K Kt
  hSt : IsClosedRicciFlowHeatKernel (I := AmbModel) (M := Mt) (S := St) (K := Kt)
  zt : TerminalKernel (S := St) (K := Kt)

end UnrollingFixed


/-! ## The open uniform-rate assertion

`UnmarkedRateStatement` (`GenericTypeI/Statements/Appendices.lean`, lines 1345--1361) is the
uniform inverse-power entropy-rate assertion at the manuscript's `unmarked-rate` paragraph.  The
manuscript explicitly leaves it open ("We leave this stronger uniform assertion open",
`paper/generic-type-i.tex`, line 28843), and the project brief item (b) says the two items the manuscript
calls open are stated as `def ... : Prop` and are not proved.  This file therefore contains no
proof of it.  The declaration is recorded here for the audit: -/



section FlowRestart

variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold AmbModel ∞ M] [IsManifold AmbModel 1 M]
  [CompactSpace M] [T2Space M] [SigmaCompactSpace M]

/-- Restart a Ricci flow at a nonnegative time `r`: the new flow is
`s ↦ F(s+r)` on `[0, T-r)`. -/
def FlowTo.restart {g0 : SmoothRiemannianMetric AmbModel M} {T : ℝ}
    (F : FlowTo (I := AmbModel) (M := M) g0 T) (r : ℝ) (hr0 : 0 ≤ r) (hrT : r < T) :
    FlowTo (I := AmbModel) (M := M) (F.S.base.metric r) (T - r) where
  time_pos := sub_pos.mpr hrT
  S := (F.S.timeShift r).timeRestrict
    (RealTimeInterval.closedOpen 0 (T - r) (sub_pos.mpr hrT))
  isSolution := by
    refine isSolutionOn_timeRestrict (isSolutionOn_timeShift F.isSolution r) ?_ ?_
    · intro s hs
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    · intro s hs
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  start := by
    simp [SolutionOn.timeRestrict_metric]
  joint := by
    intro x0 i j
    have hshift : ContMDiff (𝓘(ℝ, ℝ).prod AmbModel) (𝓘(ℝ, ℝ).prod AmbModel) ∞
        (fun p : ℝ × M => (p.1 + r, p.2)) :=
      (contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd
    refine (F.joint x0 i j).comp hshift.contMDiffOn ?_
    rintro ⟨s, y⟩ ⟨hs, hy⟩
    exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, hy⟩
  pde := by
    intro t ht x v w
    have h := F.pde (t + r) ⟨by linarith [ht.1], by linarith [ht.2]⟩ x v w
    have hshift : HasDerivWithinAt (fun s : ℝ => s + r) 1 (Set.Ici 0) t := by
      simpa using ((hasDerivAt_id t).add_const r).hasDerivWithinAt
    have hcomp := h.comp t hshift (fun s hs => by
      show s + r ∈ Set.Ici 0
      exact add_nonneg hs hr0)
    simpa [SolutionOn.timeRestrict_metric, Function.comp_def] using hcomp

omit [SigmaCompactSpace M] in
/-- The maximal-flow metric shifts: for `0 ≤ t` and `r + t < T(g0)`,
`g_{r+t} = g_r(t)` where `g_r` is the maximal flow starting at `g0(r)`. -/
theorem maximalFlowMetric_timeShift
    (g0 : SmoothRiemannianMetric AmbModel M) {r t : ℝ}
    (hr0 : 0 ≤ r) (ht0 : 0 ≤ t) (hrt : r + t < (maximalTime g0).toReal) :
    maximalFlowMetric (maximalFlowMetric g0 r) t = maximalFlowMetric g0 (r + t) := by
  have hfin : maximalTime g0 < ⊤ := by
    by_contra h
    have htop : maximalTime g0 = ⊤ := eq_top_iff.mpr (le_of_not_gt h)
    rw [htop, ENNReal.toReal_top] at hrt
    linarith
  have hTpos : 0 < (maximalTime g0).toReal := by linarith
  obtain ⟨T', hT', ⟨F⟩⟩ := exists_flowTo_gt_of_lt_maximalTime g0 (by
    rw [← ENNReal.ofReal_toReal hfin.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff hTpos).mpr hrt)
  let G := FlowTo.restart F r hr0 (by linarith)
  have hF_r : F.S.base.metric r = maximalFlowMetric g0 r :=
    (maximalFlowMetric_eq_flow g0 F hr0 (by linarith [hT', ht0])).symm
  let G' : FlowTo (I := AmbModel) (M := M) (maximalFlowMetric g0 r) (T' - r) :=
    { time_pos := G.time_pos
      S := G.S
      isSolution := G.isSolution
      start := by rw [G.start, hF_r]
      joint := G.joint
      pde := G.pde }
  have hG_t : G.S.base.metric t = maximalFlowMetric (maximalFlowMetric g0 r) t := by
    have h1 : maximalFlowMetric (maximalFlowMetric g0 r) t = G'.S.base.metric t :=
      maximalFlowMetric_eq_flow (maximalFlowMetric g0 r) G' ht0 (by linarith)
    simpa [G'] using h1.symm
  have hF_rt : F.S.base.metric (r + t) = maximalFlowMetric g0 (r + t) :=
    (maximalFlowMetric_eq_flow g0 F (by linarith) (by linarith)).symm
  calc
    maximalFlowMetric (maximalFlowMetric g0 r) t = G.S.base.metric t := hG_t.symm
    _ = F.S.base.metric (r + t) := by
      change (F.S.timeShift r).base.metric t = F.S.base.metric (r + t)
      rw [SolutionOn.timeShift_base_metric, add_comm]
    _ = maximalFlowMetric g0 (r + t) := hF_rt

end FlowRestart

end GenericTypeI
