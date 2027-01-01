module

public import GenericTypeI.Statements.Section11
public import GenericTypeI.Defs.Marking
public import GenericTypeI.Defs.EarlySeedVSpace
public import GenericTypeI.Defs.SlowBranch
public import GenericTypeI.Blackbox.BamlerKleiner
public import DGExt.Geometry.Flow.RicciFlow.Extension.Maximal.MaximalTime
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import DGExt.Geometry.Flow.RicciFlow.Linearized.LieDerivative
public import DifferentialGeometry.Geometry.LieDerivative.Tensor
public import DifferentialGeometry.Geometry.Operator.CovariantTensor
public import DifferentialGeometry.Geometry.Connection.MetricTrace.Connection
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Ricci.Regularity.Joint
public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross
public import DifferentialGeometry.Geometry.Curvature.Metric.Scaling

/-!
# Statement layer for Section 13

This file states the early-seed results of Section 13 of
`paper/generic-type-i.tex` (lines 13180--14563).  The response coefficients are not free
data: they are the chart projections `A_s(K_h)` and `L_i(v_s(K_h))` of the actual
rescaled pullback `K_h = e^s F_s^* h(T - e^{-s})` (paper lines 13298--13325), with the
cutoff and the model profiles `e_0 = g_S`, `e_1 = x g_S`, `e_2 = (x^2-2) g_S` of
lines 13198--13200.  The scalar measurement is the corresponding linearized
curvature integral `M_eta(S) = int eta DR_{Q_S}(chi_S K_h) dmu` of lines
14300--14325; the exact nonlinear difference differs from it by the usual
`o(gamma)` quadratic term, which is the order retained by the corollary.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter MeasureTheory Set Topology
open scoped Manifold ContDiff ENNReal Topology BigOperators

open DifferentialGeometry
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.SpaceOfMetrics

namespace GenericTypeI

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace M3 M] [IsManifold I3 ∞ M]
variable [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M] [T2Space M] [T3Space M]
variable {T : ℝ} {hT : 0 < T}
variable {K : M → ℝ → M → ℝ → ℝ}

local instance sec13LocalInst1 : MeasurableSpace M := borel M
local instance sec13LocalInst2 : BorelSpace M := ⟨rfl⟩

/-- A smooth symmetric two-tensor on `M`. -/
abbrev InitialTensor (M : Type u) [TopologicalSpace M] [ChartedSpace M3 M]
    [IsManifold I3 ∞ M] := (x : M) → Tensor02At (I := I3) x

/-- The `C^0` norm of an initial tensor, valued in `ℝ≥0∞`. -/
noncomputable def c0NormAt (g : SmoothRiemannianMetric I3 M) (h : InitialTensor M) : ℝ≥0∞ :=
  ⨆ x : M, ENNReal.ofReal
    (Real.sqrt (Tensor0SBundle.normSq0S (I := I3) (M := M) g x 2 (h x)))

/-- A linear functional continuous in the `C^0` norm. -/
def IsContinuousInitialFunctional (g : SmoothRiemannianMetric I3 M)
    (F : InitialTensor M → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ h : InitialTensor M,
    ENNReal.ofReal |F h| ≤ ENNReal.ofReal C * c0NormAt g h

/-- The metric as a symmetric two-tensor field. -/
noncomputable def metricAsTensor (g : SmoothRiemannianMetric I3 M) : InitialTensor M :=
  fun x => Tensor0SBundle.metricTensorField (I := I3) g x

/-- The `L²(g)` inner product `∫_M ⟨A, B⟩_g dVol_g` of two `(0,2)`-tensors on the closed
three-manifold `(M, g)` (`paper/generic-type-i.tex:13294`). -/
noncomputable def initialL2Inner (g : SmoothRiemannianMetric I3 M)
    (A B : InitialTensor M) : ℝ :=
  ∫ x : M, Tensor0SBundle.inner0S (I := I3) (M := M) g x 2 (A x) (B x)
    ∂(DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (I := I3) (M := M) g)

omit [ConnectedSpace M] [T3Space M] in
/-- On a closed three-manifold `(M, g)`, the `L²(g)` volume pairing
`initialL2Inner g A A = ∫_M |A|_g² dVol_g` of any nonzero smooth `(0,2)`-tensor field `A`
is strictly positive (`paper/generic-type-i.tex:13717`).  Unlike the impossible pointwise
definiteness on arbitrary discontinuous functions in `InitialTensor M`, this follows directly
from the continuity of `|A|_g²` and positivity of the Riemannian volume measure on nonempty
open sets. -/
theorem initialL2Inner_self_pos_of_ne_zero
    (g : SmoothRiemannianMetric I3 M)
    (A : Tensor0SBundle.Tensor0SField (𝕜 := ℝ) (E := M3) (H := M3)
      (I := I3) (M := M) (n := (∞ : WithTop ℕ∞)) 2)
    (hA : (fun x => A x) ≠ 0) :
    0 < initialL2Inner g (fun x => A x) (fun x => A x) := by
  let μ := DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (I := I3) (M := M) g
  let _ : IsLocallyFiniteMeasure μ :=
    DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure_isLocallyFiniteMeasure
      (I := I3) (M := M) g
  let _ : μ.IsOpenPosMeasure :=
    DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure_isOpenPosMeasure
      (I := I3) (M := M) g
  have hcont : Continuous (fun x : M =>
      Tensor0SBundle.normSq0S (I := I3) (M := M) g x 2 (A x)) :=
    (DifferentialGeometry.Tensor.RSTensor.normSq0S_smooth (I := I3) g A).continuous
  have hint : Integrable (fun x : M =>
      Tensor0SBundle.normSq0S (I := I3) (M := M) g x 2 (A x)) μ :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hnn : (0 : M → ℝ) ≤ fun x : M =>
      Tensor0SBundle.normSq0S (I := I3) (M := M) g x 2 (A x) :=
    fun x => Tensor0SBundle.normSq0S_nonneg (I := I3) (M := M) g x 2 (A x)
  have hex : ∃ x0 : M, A x0 ≠ 0 := by
    by_contra h
    exact hA (funext fun x => Classical.byContradiction fun hx => h ⟨x, hx⟩)
  obtain ⟨x0, hx0⟩ := hex
  have hfx0 : Tensor0SBundle.normSq0S (I := I3) (M := M) g x0 2 (A x0) ≠ 0 := by
    intro h0
    exact hx0 ((Tensor0SBundle.normSq0S_eq_zero_iff (I := I3) (M := M) g x0 2 (A x0)).mp h0)
  simpa [initialL2Inner, μ, Tensor0SBundle.normSq0S] using
    MeasureTheory.integral_pos_of_integrable_nonneg_nonzero hcont hint hnn hfx0

/-- If `e^{-J} ≤ T`, then every rescaled time `s ≥ J` evaluates the flow at a valid
unrescaled time `T - e^{-s} ∈ [0, T)`. -/
theorem earlySeed_rescaled_time_mem_Ico {T J s : ℝ}
    (hJ : Real.exp (-J) ≤ T) (hs : J ≤ s) :
    T - Real.exp (-s) ∈ Set.Ico 0 T := by
  have hpos : 0 < Real.exp (-s) := Real.exp_pos (-s)
  have hle : Real.exp (-s) ≤ Real.exp (-J) := Real.exp_le_exp.mpr (neg_le_neg hs)
  exact ⟨by linarith, by linarith⟩

/-- A smooth symmetric solution of the Lichnerowicz heat equation `∂_t h = Δ_L h` on `[0, T) × M`
(`paper/generic-type-i.tex`, line 13205).  Uses `-metricRm04At` (`paperRiemannComp`, matching
Brendle's sign convention in `brendleLichnerowiczLaplacian`). -/
structure SolvesLichnerowiczHeat
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT)) where
  h : ℝ → (x : M) → Tensor02At (I := I3) x
  hField : ℝ → Tensor0SBundle.Tensor0SField (𝕜 := ℝ) (E := M3) (H := M3)
    (I := I3) (M := M) (n := (∞ : WithTop ℕ∞)) 2
  hField_eq : ∀ t ∈ Set.Ico 0 T, ∀ x : M, hField t x = h t x
  symm : ∀ t ∈ Set.Ico 0 T, ∀ (x : M) (v w : TangentSpace I3 x),
    h t x (vec2 v w) = h t x (vec2 w v)
  normSq_continuousOn : ContinuousOn
    (fun q : ℝ × M => Tensor0SBundle.normSq0S (I := I3) (M := M)
      (S.base.metric q.1) q.2 2 (h q.1 q.2))
    (Set.Ico 0 T ×ˢ (Set.univ : Set M))
  /-- Joint spacetime smoothness of the coordinate components of `h` on `(0, T) × M`
  (matching `MetricFamilySmoothOn.frameCompSmooth`). -/
  frameCompSmooth :
    ∀ {Idx : Type} [Fintype Idx]
      (frame : Idx → (x : M) → TangentSpace I3 x) {u : Set M},
      IsLocalFrameOn I3 M3 (∞ : WithTop ℕ∞) frame u →
      ∀ i j : Idx,
        ContMDiffOn (𝓘(ℝ, ℝ).prod I3) 𝓘(ℝ, ℝ) ∞
          (fun p : ℝ × M => h p.1 p.2 (vec2 (frame i p.2) (frame j p.2)))
          (Set.Ioo 0 T ×ˢ u)
  equation : ∀ t ∈ Set.Ico 0 T, ∀ (x : M) (e : Fin 3 → TangentSpace I3 x),
    (∀ i : Fin 3, (S.base.metric t).inner x (e i) (e i) = 1) →
    (∀ i j : Fin 3, i ≠ j → (S.base.metric t).inner x (e i) (e j) = 0) →
    ∀ i j : Fin 3,
      HasDerivAt (fun s : ℝ => h s x (vec2 (e i) (e j)))
        (DifferentialGeometry.RicciFlow.Linearized.brendleLichnerowiczLaplacian
          (fun a b c d : Fin 3 => -metricRm04At (I := I3) (M := M) (S.base.metric t) x
            (vec4 (e a) (e b) (e c) (e d)))
          (fun a b : Fin 3 => if a = b then 1 else 0)
          (fun a b : Fin 3 => metricRicciAt (I := I3) (M := M) (S.base.metric t) x
            (vec2 (e a) (e b)))
          (fun a b : Fin 3 => h t x (vec2 (e a) (e b)))
          (fun a b : Fin 3 => h t x (vec2 (e a) (e b)))
          (fun a b : Fin 3 => ∑ k : Fin 3,
            DifferentialGeometry.CheegerGromovCompactness.tensor02CovDeriv
              (I := I3) (M := M) (hField t) (S.base.metric t) 2 x
              (vec4 (e k) (e k) (e a) (e b))) i j) t

/-- The quotient `|h|/(R+ρ)`. -/
noncomputable def pinchingRatio
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (W : SolvesLichnerowiczHeat (S := S)) (ρ t : ℝ) : ℝ≥0∞ :=
  ⨆ x : M, ENNReal.ofReal
    (Real.sqrt (Tensor0SBundle.normSq0S (I := I3) (M := M) (S.base.metric t) x 2
      (W.h t x)) / (S.scalar t x + ρ))

/-- Lemma `lem:ac-uniform-start` (`paper/generic-type-i.tex`, lines 13202–13213): the
multiplicative constant `C = C(C0) > 0` depends only on `C0` and is chosen before the closed
three-manifold `M`, the horizon `T`, the Ricci flow `S`, the shift `ρ > 0`, the Lichnerowicz
heat solution `W`, and the regular times `0 ≤ tstar ≤ t < T`. -/
def LemAcUniformStartStatement : Prop :=
  ∀ C0 : ℝ, ∃ C : ℝ, 0 < C ∧
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace M3 M] [IsManifold I3 ∞ M]
      [CompactSpace M] [ConnectedSpace M] [T2Space M]
      (T : ℝ) (hT : 0 < T)
      (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT)),
      IsSolutionOn (I := I3) S →
      ∀ ρ : ℝ, 0 < ρ →
        (∀ t ∈ Set.Ico 0 T, ∀ x : M,
          0 < S.scalar t x + ρ ∧
            rmNormAt (S.base.metric t) x ≤ C0 * (S.scalar t x + ρ)) →
        ∀ (W : SolvesLichnerowiczHeat (S := S)) (tstar t : ℝ),
          tstar ∈ Set.Ico 0 T → t ∈ Set.Ico 0 T → tstar ≤ t →
            pinchingRatio (S := S) W ρ t ≤
              ENNReal.ofReal (Real.exp (C * ρ * (t - tstar))) *
                pinchingRatio (S := S) W ρ tstar

/-- The Hilbert dual through `V -> H`. -/
noncomputable def hilbertDual {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (ι : V →L[ℝ] H) (v : V) : V →L[ℝ] ℝ :=
  (innerSL ℝ (ι v)).comp ι

/-- A weak energy solution `u ∈ L²(I; V)` with weak derivative `u' ∈ L²(I; V*)` and continuous
`H`-valued representative `uH ∈ C(I; H)` (`uH = ι ∘ u` a.e.) of `u' = (L + B_t) u + f` on
`I = [a, b]` (`paper/generic-type-i.tex`, lines 13248--13285).  The datum `f` is required to be
square-integrable; strong measurability is imposed as an explicit hypothesis of the energy
statement below, where it is used, rather than silently derived from the norm integral. -/
def IsWeakParabolicEnergySolution {H V : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (ι : V →L[ℝ] H) (L : V →L[ℝ] (V →L[ℝ] ℝ))
    (B : ℝ → V →L[ℝ] (V →L[ℝ] ℝ)) (f : ℝ → V →L[ℝ] ℝ)
    (a b : ℝ) (uH : ℝ → H) (u : ℝ → V) (u' : ℝ → (V →L[ℝ] ℝ)) : Prop :=
  ContinuousOn uH (Set.Icc a b) ∧
    AEStronglyMeasurable u (volume.restrict (Set.Icc a b)) ∧
    IntegrableOn (fun s => ‖u s‖ ^ 2) (Set.Icc a b) ∧
    (∀ᵐ s ∂(volume.restrict (Set.Icc a b)), uH s = ι (u s)) ∧
    AEStronglyMeasurable u' (volume.restrict (Set.Icc a b)) ∧
    IntegrableOn (fun s => ‖u' s‖ ^ 2) (Set.Icc a b) ∧
    (∀ (v : V) (t₁ t₂ : ℝ), t₁ ∈ Set.Icc a b → t₂ ∈ Set.Icc a b →
      inner ℝ (uH t₂) (ι v) - inner ℝ (uH t₁) (ι v) = ∫ s in t₁..t₂, u' s v) ∧
    (∀ᵐ s ∂(volume.restrict (Set.Icc a b)), u' s = L (u s) + B s (u s) + f s)

/-- Stand-alone theorem `unit-parabolic-form` (`paper/generic-type-i.tex`, lines 13248–13285):
weak energy estimate on a bounded time interval `I = [a, b]` of length at most `2` for a Hilbert
triple `V ⊂ H ⊂ V*` (`ι : V →L[ℝ] H` injective with dense range), coercivity
`-(L v v) + C₀ ‖ι v‖² ≥ c₀ ‖v‖²` (`c₀ > 0`, `C₀ ≥ 0`), and perturbation `‖B t‖ ≤ δ ≤ c₀ / 2`:
1. Every weak energy solution `u ∈ L²(I; V)` with `u' ∈ L²(I; V*)` and `f ∈ L²(I; V*)` of
   `u' = (L + B_t) u + f` satisfies `sup_I ‖uH t‖ ≤ C (‖uH a‖ + √(∫_I ‖f s‖²))` and
   `√(∫_I ‖u t‖²) ≤ C (‖uH a‖ + √(∫_I ‖f s‖²))`.
2. (Comparison for ANY given homogeneous evolutions, with NO operator-norm measurability
   assumption on `B`): for any `h ∈ H` and any weak homogeneous solutions `(uBH, uB, uB')` of
   `u' = (L + B_t) u` and `(u0H, u0, u0')` of `u' = L u` with `uBH a = u0H a = h`,
   `‖uBH b - u0H b‖ ≤ C δ ‖h‖`.
3. (Existence + operator-norm bound under `AEStronglyMeasurable B`): when `B` is operator-norm
   `AEStronglyMeasurable`, the homogeneous evolutions `UB, U0 : H →L[ℝ] H` exist and satisfy
   `‖UB - U0‖ ≤ C δ`.
The constant `C > 0` depends only on `(C0, c0)` and the upper interval-length bound `2`. -/
def Sec13UnitParabolicEnergyEstimateStatement : Prop :=
  ∀ (C0 c0 : ℝ), 0 ≤ C0 → 0 < c0 →
    ∃ C : ℝ, 0 < C ∧
      ∀ (H V : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
        (ι : V →L[ℝ] H), Function.Injective ι → DenseRange ι →
        ∀ (L : V →L[ℝ] (V →L[ℝ] ℝ)),
          (∀ v : V, -(L v v) + C0 * ‖ι v‖ ^ 2 ≥ c0 * ‖v‖ ^ 2) →
          ∀ (a b : ℝ), a ≤ b → b - a ≤ 2 →
            (∀ (B : ℝ → V →L[ℝ] (V →L[ℝ] ℝ)) (f : ℝ → V →L[ℝ] ℝ)
              (uH : ℝ → H) (u : ℝ → V) (u' : ℝ → (V →L[ℝ] ℝ)),
              (∀ t ∈ Set.Icc a b, ‖B t‖ ≤ c0 / 2) →
              IntegrableOn (fun s => ‖f s‖ ^ 2) (Set.Icc a b) →
              AEStronglyMeasurable f (volume.restrict (Set.Icc a b)) →
              IsWeakParabolicEnergySolution ι L B f a b uH u u' →
                (∀ t ∈ Set.Icc a b, ‖uH t‖ ≤
                  C * (‖uH a‖ + Real.sqrt (∫ s in Set.Icc a b, ‖f s‖ ^ 2))) ∧
                  Real.sqrt (∫ t in Set.Icc a b, ‖u t‖ ^ 2) ≤
                    C * (‖uH a‖ + Real.sqrt (∫ s in Set.Icc a b, ‖f s‖ ^ 2))) ∧
            (∀ (δ : ℝ), 0 ≤ δ → δ ≤ c0 / 2 →
              ∀ (B : ℝ → V →L[ℝ] (V →L[ℝ] ℝ)),
                (∀ t ∈ Set.Icc a b, ‖B t‖ ≤ δ) →
                ∀ (h : H) (uBH u0H : ℝ → H) (uB u0 : ℝ → V) (uB' u0' : ℝ → (V →L[ℝ] ℝ)),
                  IsWeakParabolicEnergySolution ι L B (fun _ => 0) a b uBH uB uB' →
                  IsWeakParabolicEnergySolution ι L (fun _ => 0) (fun _ => 0) a b u0H u0 u0' →
                  uBH a = h → u0H a = h →
                  ‖uBH b - u0H b‖ ≤ C * δ * ‖h‖) ∧
            (∀ (δ : ℝ), 0 ≤ δ → δ ≤ c0 / 2 →
              ∀ (B : ℝ → V →L[ℝ] (V →L[ℝ] ℝ)),
                AEStronglyMeasurable B (volume.restrict (Set.Icc a b)) →
                (∀ t ∈ Set.Icc a b, ‖B t‖ ≤ δ) →
                ∃ UB U0 : H →L[ℝ] H,
                  (∀ h : H, ∃ (uBH : ℝ → H) (uB : ℝ → V) (uB' : ℝ → (V →L[ℝ] ℝ)),
                    IsWeakParabolicEnergySolution ι L B (fun _ => 0) a b uBH uB uB' ∧
                    uBH a = h ∧ uBH b = UB h) ∧
                  (∀ h : H, ∃ (u0H : ℝ → H) (u0 : ℝ → V) (u0' : ℝ → (V →L[ℝ] ℝ)),
                    IsWeakParabolicEnergySolution ι L (fun _ => 0) (fun _ => 0) a b u0H u0 u0' ∧
                    u0H a = h ∧ u0H b = U0 h) ∧
                  ‖UB - U0‖ ≤ C * δ)

/-- Strong pointwise `V`-differentiable special case of `Sec13UnitParabolicEnergyEstimateStatement`
(with supplied forward and adjoint trajectories). -/
def Sec13UnitParabolicEnergyEstimateStrongStatement : Prop :=
  ∀ (C0 c0 : ℝ), 0 ≤ C0 → 0 < c0 →
    ∃ C : ℝ, 0 < C ∧
      ∀ (H V : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
        (ι : V →L[ℝ] H), DenseRange ι →
        ∀ (L : V →L[ℝ] (V →L[ℝ] ℝ)),
          (∀ v : V, -(L v v) + C0 * ‖ι v‖ ^ 2 ≥ c0 * ‖v‖ ^ 2) →
          ∀ (a b : ℝ), a ≤ b → b - a ≤ 2 →
            (∀ (B : ℝ → V →L[ℝ] (V →L[ℝ] ℝ)) (f : ℝ → V →L[ℝ] ℝ)
              (u u' : ℝ → V),
              (∀ t ∈ Set.Icc a b, ‖B t‖ ≤ c0 / 2) →
              IntegrableOn (fun s => ‖f s‖ ^ 2) (Set.Icc a b) →
              AEStronglyMeasurable f (volume.restrict (Set.Icc a b)) →
              (∀ t ∈ Set.Icc a b,
                HasDerivAt u (u' t) t ∧
                  hilbertDual ι (u' t) = L (u t) + B t (u t) + f t) →
                (∀ t ∈ Set.Icc a b, ‖ι (u t)‖ ≤
                  C * (‖ι (u a)‖ + Real.sqrt (∫ s in Set.Icc a b, ‖f s‖ ^ 2))) ∧
                  Real.sqrt (∫ t in Set.Icc a b, ‖u t‖ ^ 2) ≤
                    C * (‖ι (u a)‖ + Real.sqrt (∫ s in Set.Icc a b, ‖f s‖ ^ 2))) ∧
            (∀ (δ : ℝ), 0 ≤ δ → δ ≤ c0 / 2 →
              ∀ (B : ℝ → V →L[ℝ] (V →L[ℝ] ℝ))
                (uB uB' u0 u0' w w' : ℝ → V),
                (∀ t ∈ Set.Icc a b, ‖B t‖ ≤ δ) →
                ι (uB a) = ι (u0 a) →
                (∀ t ∈ Set.Icc a b,
                  HasDerivAt uB (uB' t) t ∧
                    hilbertDual ι (uB' t) = L (uB t) + B t (uB t)) →
                (∀ t ∈ Set.Icc a b,
                  HasDerivAt u0 (u0' t) t ∧
                    hilbertDual ι (u0' t) = L (u0 t)) →
                (∀ t ∈ Set.Icc a b,
                  HasDerivAt w (w' t) t ∧
                    ∀ v : V, inner ℝ (ι (w' t)) (ι v) = -(L v (w t))) →
                |inner ℝ (ι (uB b) - ι (u0 b)) (ι (w b))| ≤
                  C * δ * ‖ι (uB a)‖ * ‖ι (w b)‖)

/-! ## Chart, cutoff and pullback data of the early-seed construction -/

/-- A smooth symmetric two-tensor field on the model cylinder. -/
abbrev EarlySeedField (s : ℕ) :=
  Tensor0SBundle.Tensor0SField (𝕜 := ℝ) (I := Sec10CylModel) (M := Sec10Cyl)
    (n := (∞ : WithTop ℕ∞)) s

/-- The axial tensor `dx²` on the model cylinder. -/
noncomputable def earlySeedDx2 (y : Sec10Cyl) :
    Tensor02At (I := Sec10CylModel) (M := Sec10Cyl) y :=
  TensorLieDeriv.mpullbackTensor0S (I := Sec10CylModel) (M := Sec10Cyl)
    (I' := 𝓘(ℝ, ℝ)) (M' := ℝ) (fun y : Sec10Cyl => y.2)
    (fun t => Tensor0SBundle.metricTensorField (I := 𝓘(ℝ, ℝ)) (M := ℝ)
      (euclideanMetric (E := ℝ)) t) y

/-- The spherical profile `e_0 = g_S` on the model cylinder. -/
noncomputable def earlySeedE0 (y : Sec10Cyl) :
    Tensor02At (I := Sec10CylModel) (M := Sec10Cyl) y :=
  Tensor0SBundle.metricTensorField (I := Sec10CylModel) (M := Sec10Cyl)
      cylinderModelMetric y - earlySeedDx2 y

/-- The signed-axis profile `e_1 = x g_S` (`paper:13198`). -/
noncomputable def earlySeedE1 (y : Sec10Cyl) :
    Tensor02At (I := Sec10CylModel) (M := Sec10Cyl) y :=
  y.2 • earlySeedE0 y

/-- The reflected-axis profile `e_2 = (x² - 2) g_S` (`paper:13198`). -/
noncomputable def earlySeedE2 (y : Sec10Cyl) :
    Tensor02At (I := Sec10CylModel) (M := Sec10Cyl) y :=
  (y.2 ^ 2 - 2) • earlySeedE0 y

/-- The Gaussian `L²` pairing `(A,B) = ∫ <A,B>_ḡ dμ` of two cylinder tensors
(`paper:13195--13199`). -/
noncomputable def earlySeedL2Inner
    (A B : (y : Sec10Cyl) → Tensor02At (I := Sec10CylModel) (M := Sec10Cyl) y) : ℝ :=
  ∫ y, Tensor0SBundle.inner0S (I := Sec10CylModel) (M := Sec10Cyl)
    cylinderModelMetric y 2 (A y) (B y) ∂cylinderGaussianMeasure

/-- The Gaussian `L²` norm of a cylinder tensor. -/
noncomputable def earlySeedL2Norm
    (A : (y : Sec10Cyl) → Tensor02At (I := Sec10CylModel) (M := Sec10Cyl) y) : ℝ :=
  Real.sqrt (∫ y, Tensor0SBundle.normSq0S (I := Sec10CylModel) (M := Sec10Cyl)
    cylinderModelMetric y 2 (A y) ∂cylinderGaussianMeasure)

/-- The `H¹(dμ)` norm-squared of a smooth cylinder tensor, the `V`-norm of
`paper:13194--13196` (the `H¹` norm of the Gaussian-weighted tensor). -/
noncomputable def earlySeedVNormSq (A : EarlySeedField 2) : ℝ :=
  ∫ y, (Tensor0SBundle.normSq0S (I := Sec10CylModel) (M := Sec10Cyl)
      cylinderModelMetric y 2 (A y) +
    Tensor0SBundle.normSq0S (I := Sec10CylModel) (M := Sec10Cyl)
      cylinderModelMetric y 3
      (metricNabla0S (I := Sec10CylModel) (M := Sec10Cyl) cylinderModelMetric A y))
    ∂cylinderGaussianMeasure

/-- Extended nonnegative `H¹(dμ)` norm-squared (`V`-norm squared) of a smooth cylinder
tensor, valued in `ℝ≥0∞` via `lintegral` so non-integrable integrands evaluate to `⊤`
rather than collapsing to `0` (`paper:13194--13196`). -/
noncomputable def earlySeedVNormSqENNReal (A : EarlySeedField 2) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal
    (Tensor0SBundle.normSq0S (I := Sec10CylModel) (M := Sec10Cyl)
        cylinderModelMetric y 2 (A y) +
      Tensor0SBundle.normSq0S (I := Sec10CylModel) (M := Sec10Cyl)
        cylinderModelMetric y 3
        (metricNabla0S (I := Sec10CylModel) (M := Sec10Cyl) cylinderModelMetric A y))
    ∂cylinderGaussianMeasure

/-- The rescaled pullback tensor `K_h(s) = e^s F_s^* h(T - e^{-s})` of a linearized
solution, evaluated pointwise (`paper/generic-type-i.tex`, line 13298). -/
noncomputable def earlySeedPullback
    (T : ℝ) (h : ℝ → (x : M) → Tensor02At (I := I3) x)
    (F : Sec10CylChart M) (s : ℝ) :
    (y : Sec10Cyl) → Tensor02At (I := Sec10CylModel) (M := Sec10Cyl) y :=
  fun y => Real.exp s •
    (TensorLieDeriv.mpullbackTensor0S (I := Sec10CylModel) (M := Sec10Cyl)
      (I' := I3) (M' := M) F.toFun (fun x => h (T - Real.exp (-s)) x) y)

/-- The pullback tensor `K_h`, written with the class of the linearized solution. -/
noncomputable def earlySeedPullbackOf
    {S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    (W : SolvesLichnerowiczHeat (S := S))
    (F : Sec10CylChart M) (s : ℝ) :
    (y : Sec10Cyl) → Tensor02At (I := Sec10CylModel) (M := Sec10Cyl) y :=
  earlySeedPullback T W.h F s

/-- The time-translation profile `C_s = 2 Ric(Q_s)` (`paper:13199`), cut off by `χ_s`. -/
noncomputable def earlySeedRicciProfile
    (Q : SmoothRiemannianMetric Sec10CylModel Sec10Cyl) :
    (y : Sec10Cyl) → Tensor02At (I := Sec10CylModel) (M := Sec10Cyl) y :=
  fun y => (2 : ℝ) • metricRicci (I := Sec10CylModel) (M := Sec10Cyl) Q y

/-- The coefficient `A_s(K) = (χ_s K, e_0)/(χ_s C_s, e_0)` of `paper:13299--13300`. -/
noncomputable def earlySeedACoeff
    (Q : SmoothRiemannianMetric Sec10CylModel Sec10Cyl) (χ : Sec10Cyl → ℝ)
    (K : (y : Sec10Cyl) → Tensor02At (I := Sec10CylModel) (M := Sec10Cyl) y) : ℝ :=
  earlySeedL2Inner (fun y => χ y • K y) earlySeedE0 /
    earlySeedL2Inner (fun y => χ y • earlySeedRicciProfile Q y) earlySeedE0

/-- The projected tensor `v_s(K) = χ_s K - A_s(K) χ_s C_s` of `paper:13300`. -/
noncomputable def earlySeedV
    (Q : SmoothRiemannianMetric Sec10CylModel Sec10Cyl)
    (χ : Sec10Cyl → ℝ)
    (K : (y : Sec10Cyl) → Tensor02At (I := Sec10CylModel) (M := Sec10Cyl) y) :
    (y : Sec10Cyl) → Tensor02At (I := Sec10CylModel) (M := Sec10Cyl) y :=
  let a := earlySeedACoeff Q χ K
  fun y => χ y • K y - a • (χ y • earlySeedRicciProfile Q y)

/-- The mode coefficient `L_i(v) = (v,e_i)/‖e_i‖²` of `paper:13300--13302`; `i = 1` on a
signed axis and `i = 2` on a reflected axis. -/
noncomputable def earlySeedLCoeff
    (q : Sec10CylinderQuotient)
    (v : (y : Sec10Cyl) → Tensor02At (I := Sec10CylModel) (M := Sec10Cyl) y) : ℝ :=
  let e : (y : Sec10Cyl) → Tensor02At (I := Sec10CylModel) (M := Sec10Cyl) y :=
    if q = .reflected then earlySeedE2 else earlySeedE1
  earlySeedL2Inner v e / earlySeedL2Inner e e

/-- The reflected `dx²`-projection coefficient `c(v) = (v,dx²)/‖dx²‖²` of
`paper:13308`.  It is the coefficient paired with the limiting shape tensor
`Y(v) = c(v) dx² + Λ(v) e₂` on a reflected axis. -/
noncomputable def earlySeedCCoeff
    (v : (y : Sec10Cyl) → Tensor02At (I := Sec10CylModel) (M := Sec10Cyl) y) : ℝ :=
  earlySeedL2Inner v earlySeedDx2 / earlySeedL2Inner earlySeedDx2 earlySeedDx2

/-- The limiting shape tensor `Y(v)` of `paper:13302--13306`. -/
noncomputable def earlySeedShapeLimit
    (q : Sec10CylinderQuotient) (Lfun cfun : InitialTensor M → ℝ)
    (v : InitialTensor M) :
    (y : Sec10Cyl) → Tensor02At (I := Sec10CylModel) (M := Sec10Cyl) y :=
  fun y => if q = .reflected then
      cfun v • earlySeedDx2 y + Lfun v • earlySeedE2 y
    else Lfun v • earlySeedE1 y

/-- The chart family of `prop:proper-early-seed`, with the axial cutoff `χ_s(x)` of
`paper:13191--13193` (a function of `x`, even in `x`).  The exponents satisfy `m0 ≥ 2`
and `p0 > 1` as in `paper:13182--13188`.  The cutoff is data because the paper fixes
one; the response coefficients below are nevertheless built from it explicitly, not
left free. -/
structure EarlySeedCharts (S : SolutionOn (I := I3) (M := M)
    (RealTimeInterval.closedOpen 0 T hT)) where
  chart : ℝ → Sec10CylChart M
  smooth : SmoothChartFamily chart
  m0 : ℝ
  p0 : ℝ
  c0 : ℝ
  hm : 0 < m0
  hm2 : 2 ≤ m0
  hp : 1 < p0
  hc : 0 ≤ c0
  accuracy : ∀ᶠ s in atTop,
    metricCkError (scaledChartMetric (chart s) (S.base.metric (T - Real.exp (-s))) s) 4
      (tube (s ^ m0)) ≤ ENNReal.ofReal (c0 * s ^ (-p0))
  /-- The cutoff `χ_s`, even and supported strictly inside `tube (s^m0)`. -/
  cutoff : ℝ → Sec10Cyl → ℝ
  cutoff_smooth : ∀ s, ContMDiff Sec10CylModel 𝓘(ℝ, ℝ) ∞ (cutoff s)
  cutoff_axial : ∀ s y z, y.2 = z.2 → cutoff s y = cutoff s z
  cutoff_even : ∀ s y, cutoff s (y.1, -y.2) = cutoff s y
  cutoff_support : ∀ s : ℝ, 0 < s → ∀ y, cutoff s y ≠ 0 → |y.2| < s ^ m0
  cutoff_eq_one : ∀ s : ℝ, 0 < s → ∀ y, |y.2| ≤ (1 / 2) * s ^ m0 → cutoff s y = 1

/-- The cutoff tensor `χ_s • A`. -/
noncomputable def earlySeedCutoffField (χ : Sec10Cyl → ℝ)
    (hχ : ContMDiff Sec10CylModel 𝓘(ℝ, ℝ) ∞ χ) (A : EarlySeedField 2) : EarlySeedField 2 :=
  Tensor0SBundle.tensor0SFieldSmulByFun (n := (∞ : WithTop ℕ∞)) χ hχ A

/-- The cutoff Ricci profile `χ_s • 2 Ric(Q_s)` as a smooth field. -/
noncomputable def earlySeedRicciField
    (Q : SmoothRiemannianMetric Sec10CylModel Sec10Cyl) (χ : Sec10Cyl → ℝ)
    (hχ : ContMDiff Sec10CylModel 𝓘(ℝ, ℝ) ∞ χ) : EarlySeedField 2 :=
  Tensor0SBundle.tensor0SFieldSmulByFun (n := (∞ : WithTop ℕ∞)) χ hχ
    ((2 : ℝ) • metricRicci (I := Sec10CylModel) (M := Sec10Cyl) Q)

/-- The projected smooth field `v_s(K)` with a supplied smooth pullback field `A`. -/
noncomputable def earlySeedVField
    (Q : SmoothRiemannianMetric Sec10CylModel Sec10Cyl) (χ : Sec10Cyl → ℝ)
    (hχ : ContMDiff Sec10CylModel 𝓘(ℝ, ℝ) ∞ χ) (A : EarlySeedField 2) : EarlySeedField 2 :=
  earlySeedCutoffField χ hχ A -
    (earlySeedACoeff Q χ (fun y => A y)) • earlySeedRicciField Q χ hχ

/-! ## Linearized scalar curvature measurement -/

/-- The evaluation of a scalar `(0,0)`-tensor at a point. -/
def earlySeedZeroEval {y : Sec10Cyl}
    (A : Tensor0SBundle.Tensor0SSpace 0 (I := Sec10CylModel) (M := Sec10Cyl) y) : ℝ :=
  A (fun i => Fin.elim0 i)

/-- The linearized scalar curvature `DR_Q(k)` of `paper:14308--14325` and
`paper:17010`, in the standard form
`DR_Q(k) = -Δ_Q(tr_Q k) + div_Q div_Q k - <Ric_Q,k>_Q`.
On the model cylinder this gives `DR(e_1) = -x`, `DR(e_2) = -(x²-2) - 4` and
`DR(dx²) = 0`, exactly the manuscript's `-H_i - 2H_i''` formula. -/
noncomputable def earlySeedScalarFirstVariation
    (Q : SmoothRiemannianMetric Sec10CylModel Sec10Cyl) (k : EarlySeedField 2)
    (y : Sec10Cyl) : ℝ :=
  let tr : Sec10Cyl → ℝ := fun z =>
    metricTracePair0SAt (I := Sec10CylModel) (M := Sec10Cyl) Q (k z);
  let ddiv : Sec10Cyl → ℝ := fun z =>
    earlySeedZeroEval (covDiv0SField (I := Sec10CylModel) (M := Sec10Cyl) Q
      (covDiv0SField (I := Sec10CylModel) (M := Sec10Cyl) Q k) z);
  - metricTracePair0SAt (I := Sec10CylModel) (M := Sec10Cyl) Q
      (hessianTensorAt (I := Sec10CylModel) (M := Sec10Cyl) Q tr y) +
    ddiv y -
    Tensor0SBundle.inner0S (I := Sec10CylModel) (M := Sec10Cyl) Q y 2
      (metricRicci (I := Sec10CylModel) (M := Sec10Cyl) Q y) (k y)

/-- The scalar measurement `M_η(Q,χK) = ∫ η DR_Q(χK) dμ` of `paper:14300--14325`. -/
noncomputable def earlySeedScalarMeasure
    (Q : SmoothRiemannianMetric Sec10CylModel Sec10Cyl)
    (η : Sec10Cyl → ℝ) (χ : Sec10Cyl → ℝ)
    (hχ : ContMDiff Sec10CylModel 𝓘(ℝ, ℝ) ∞ χ) (A : EarlySeedField 2) : ℝ :=
  ∫ y, η y * earlySeedScalarFirstVariation Q (earlySeedCutoffField χ hχ A) y
    ∂cylinderGaussianMeasure

/-- The exponent `lambda` of Section 13. -/
def earlyLambda (q : Sec10CylinderQuotient) : ℝ := if q = .reflected then 0 else 1 / 2

/-- A smooth symmetric solution of the linearized Ricci--DeTurck / Lichnerowicz heat equation
`∂_t h = Δ_L h` on `[0, T) × M` with initial value `v` (`paper/generic-type-i.tex`, line 13298).
The field `pullbackField C` is a smooth representative of the pointwise pullback
`e^s F_s^* h(T-e^{-s})`; its values are pinned by `pullbackField_eq`, so it carries no
coefficient data. -/
structure LinRicDeTurckSolution (S : SolutionOn (I := I3) (M := M)
    (RealTimeInterval.closedOpen 0 T hT)) (v : InitialTensor M)
    extends SolvesLichnerowiczHeat (S := S) where
  initial : h 0 = v
  pullbackField : (C : Sec10CylChart M) → ℝ → EarlySeedField 2
  pullbackField_eq : ∀ (C : Sec10CylChart M) (s : ℝ) (y : Sec10Cyl),
    pullbackField C s y =
      earlySeedPullback T toSolvesLichnerowiczHeat.h C s y

/-- The chart coefficients `A_s(K_h)` and `L_i(v_s(K_h))`, tied to the actual pullback
(no free coefficient fields). -/
noncomputable def earlySeedTimeCoeffWith
    {S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {v : InitialTensor M} (C : EarlySeedCharts (S := S))
    (χ : ℝ → Sec10Cyl → ℝ) (W : LinRicDeTurckSolution (S := S) v) (s : ℝ) : ℝ :=
  let Q := scaledChartMetric (C.chart s) (S.base.metric (T - Real.exp (-s))) s
  earlySeedACoeff Q (χ s) (earlySeedPullbackOf (S := S) W.toSolvesLichnerowiczHeat
    (C.chart s) s)

/-- The chart coefficient `A_s(K_h)` with the chart's fixed cutoff. -/
noncomputable def earlySeedTimeCoeff
    {S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {v : InitialTensor M} (C : EarlySeedCharts (S := S))
    (W : LinRicDeTurckSolution (S := S) v) (s : ℝ) : ℝ :=
  earlySeedTimeCoeffWith (S := S) C C.cutoff W s

/-- The shape coefficient `L_i(v_s(K_h))` (no free field). -/
noncomputable def earlySeedShapeCoeffWith
    {S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {v : InitialTensor M} (q : Sec10CylinderQuotient) (C : EarlySeedCharts (S := S))
    (χ : ℝ → Sec10Cyl → ℝ) (W : LinRicDeTurckSolution (S := S) v) (s : ℝ) : ℝ :=
  let Q := scaledChartMetric (C.chart s) (S.base.metric (T - Real.exp (-s))) s
  earlySeedLCoeff q (earlySeedV Q (χ s)
    (earlySeedPullbackOf (S := S) W.toSolvesLichnerowiczHeat (C.chart s) s))

/-- The shape coefficient `L_i(v_s(K_h))` with the chart's fixed cutoff. -/
noncomputable def earlySeedShapeCoeff
    {S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {v : InitialTensor M} (q : Sec10CylinderQuotient) (C : EarlySeedCharts (S := S))
    (W : LinRicDeTurckSolution (S := S) v) (s : ℝ) : ℝ :=
  earlySeedShapeCoeffWith (S := S) q C C.cutoff W s

/-- The `dx²` coefficient `c(v)` on the reflected quotient, with an explicit cutoff. -/
noncomputable def earlySeedDx2CoeffWith
    {S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {v : InitialTensor M} (C : EarlySeedCharts (S := S))
    (χ : ℝ → Sec10Cyl → ℝ) (W : LinRicDeTurckSolution (S := S) v) (s : ℝ) : ℝ :=
  let Q := scaledChartMetric (C.chart s) (S.base.metric (T - Real.exp (-s))) s
  earlySeedL2Inner (earlySeedV Q (χ s)
    (earlySeedPullbackOf (S := S) W.toSolvesLichnerowiczHeat (C.chart s) s)) earlySeedDx2 /
    earlySeedL2Inner earlySeedDx2 earlySeedDx2

/-- The `dx²` coefficient `c(v)` on the reflected quotient. -/
noncomputable def earlySeedDx2Coeff
    {S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {v : InitialTensor M} (C : EarlySeedCharts (S := S))
    (W : LinRicDeTurckSolution (S := S) v) (s : ℝ) : ℝ :=
  earlySeedDx2CoeffWith (S := S) C C.cutoff W s

/-! ## Early-seed data and the two Section 13 statements -/

/-- The endpoint-indexed geometric part of `ProperEarlySeedData`: a chart family tied to
the terminal kernel `z` and to the chosen quotient `tangent`.  The fields
`tangent_spec`, `charts_quotient`, `charts_embedding`, `charts_center` and
`charts_cutoff_standard` are what prevent a certificate obtained at one endpoint `z`
from being retagged and reused at another endpoint, or with a different quotient or
cutoff. -/
structure EarlySeedChartCertificate
    (M : Type u) [TopologicalSpace M] [ChartedSpace M3 M] [IsManifold I3 ∞ M]
    [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M] [T2Space M] [T3Space M]
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ)
    (z : TerminalKernel (S := S) (K := K)) where
  /-- The chosen cylindrical quotient at the endpoint `z`. -/
  tangent : Sec10CylinderQuotient
  /-- The chart family of the early-seed construction. -/
  charts : EarlySeedCharts (S := S)
  /-- The quotient is the endpoint's tangent kind. -/
  tangent_spec : Sec05RestHasCylindricalTangent (S := S) (K := K) (T := T) (hT := hT) z
    tangent.toCylinderKind
  /-- Every chart has the chosen quotient. -/
  charts_quotient : ∀ s : ℝ, (charts.chart s).quotient = tangent
  /-- The charts induce quotient embeddings on the late tubes. -/
  charts_embedding : ∀ᶠ s in atTop,
    Sec10QuotientTubeEmbedding (charts.chart s) (s ^ charts.m0)
  /-- The central sections stay a bounded distance from the endpoint's `H_3`-centers. -/
  charts_center : ∀ᶠ s in atTop, ∀ p : M,
    Sec10IsH3CenterAt (S := S) (K := K) z (T - Real.exp (-s)) p →
      ∃ y : Sec10Cyl, y.2 = 0 ∧
        riemannianEDistOf (I := I3) (rescaledFlowMetric (S := S) s) p
          ((charts.chart s).toFun y) ≤ ENNReal.ofReal charts.c0
  /-- The cutoff is the fixed scaled standard profile on positive rescaled time. -/
  charts_cutoff_standard : ∀ s : ℝ, 0 < s → ∀ y : Sec10Cyl,
    charts.cutoff s y = standardCutoffProfile.fn (y.2 / s ^ charts.m0)
  /-- Certified onset from which the chart family is jointly smooth on an open neighborhood
  of the growing tube (`paper/generic-type-i.tex:9517--9519`). -/
  charts_smooth_onset : ℝ
  /-- Joint spacetime smoothness of `charts.chart` on an open neighborhood `U` of the late
  tube `{p | charts_smooth_onset ≤ p.1 ∧ p.2 ∈ tube (p.1 ^ charts.m0)}`, supplied directly by
  the Section 10 coherent-chart construction without any response-limit hypothesis. -/
  charts_local_smooth_on : ∃ U : Set (ℝ × Sec10Cyl), IsOpen U ∧
    {p : ℝ × Sec10Cyl | charts_smooth_onset ≤ p.1 ∧ p.2 ∈ tube (p.1 ^ charts.m0)} ⊆ U ∧
    SmoothChartFamilyOn charts.chart U

/-- Extended nonnegative unit-interval `L²([j, j+1]; V)` energy squared
`∫⁻ s in [j, j+1], ‖v_s(K_h)‖_V² ds` in `ℝ≥0∞` (`paper:13320--13321`).  Using the extended
Lebesgue integral `∫⁻` on `Set.Icc (j : ℝ) ((j : ℝ) + 1)` ensures that non-integrable
measurable nonnegative integrands evaluate to `⊤` rather than collapsing to `0` via
`intervalIntegral.integral_undef` (note that unbounded integrable functions can still have
finite integral, and genuine `L²([j, j+1]; V)` membership additionally requires
`AEStronglyMeasurable` of the `EarlySeedSobolevV D.tangent`-valued trajectory, established below
directly from `IsSolutionOn`, local `SmoothChartFamilyOn` (on an open neighborhood of the
late cutoff support, without global smoothness on `ℝ × Sec10Cyl`), and `W.frameCompSmooth`
(without any auxiliary `hGeom` hypothesis) by `earlySeedSobolevTrajectory_aestronglyMeasurable`
and `ProperEarlySeedData.unit_interval_sobolev_memLp_and_l2_bound`). -/
noncomputable def earlySeedUnitIntervalEnergySq
    {S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    (C : EarlySeedCharts (S := S))
    {v : InitialTensor M} (W : LinRicDeTurckSolution (S := S) v) (j : ℤ) : ℝ≥0∞ :=
  ∫⁻ s in Set.Icc (j : ℝ) ((j : ℝ) + 1),
    earlySeedVNormSqENNReal (earlySeedVField
      (scaledChartMetric (C.chart s)
        (S.base.metric (T - Real.exp (-s))) s) (C.cutoff s)
      (C.cutoff_smooth s) (W.pullbackField (C.chart s) s))

/-- The actual `EarlySeedSobolevV q`-valued (`V = H¹(Sym² T*Z, dμ)` for the chosen quotient `q`)
projected trajectory `s ↦ v_s(K_h)` of `paper:13184, 13300, 13320`. -/
noncomputable def earlySeedSobolevTrajectory
    {S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    (q : Sec10CylinderQuotient) (C : EarlySeedCharts (S := S))
    {v : InitialTensor M} (W : LinRicDeTurckSolution (S := S) v) (s : ℝ) :
    EarlySeedSobolevV q :=
  earlySeedToSobolevV q (earlySeedVField
    (scaledChartMetric (C.chart s)
      (S.base.metric (T - Real.exp (-s))) s) (C.cutoff s)
    (C.cutoff_smooth s) (W.pullbackField (C.chart s) s))

/-- The ambient `EarlySeedVSpace`-valued projected trajectory (coerced from `EarlySeedSobolevV`). -/
noncomputable def earlySeedVTrajectory
    {S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    (C : EarlySeedCharts (S := S))
    {v : InitialTensor M} (W : LinRicDeTurckSolution (S := S) v) (s : ℝ) : EarlySeedVSpace :=
  earlySeedToV (earlySeedVField
    (scaledChartMetric (C.chart s)
      (S.base.metric (T - Real.exp (-s))) s) (C.cutoff s)
    (C.cutoff_smooth s) (W.pullbackField (C.chart s) s))

/-- Early-seed data of Proposition `prop:proper-early-seed` (`paper/generic-type-i.tex`, lines
13287--13325).  The response coefficients are the explicit chart projections
`earlySeedTimeCoeff`/`earlySeedShapeCoeff`; the structure contains only their asserted
limits and the uniform tensor and unit-interval estimates of `paper:13319--13321`.
There is no free `timeCoeff`, `shapeCoeff` or `scalarMeasure` field. -/
structure ProperEarlySeedData (M : Type u) [TopologicalSpace M] [ChartedSpace M3 M]
    [IsManifold I3 ∞ M] [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M]
    [T2Space M] [T3Space M]
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel (S := S) (K := K))
    extends EarlySeedChartCertificate (M := M) (S := S) (K := K) (z := z) where
  Tfun : InitialTensor M → ℝ
  Lfun : InitialTensor M → ℝ
  cfun : InitialTensor M → ℝ
  g0 : SmoothRiemannianMetric I3 M
  g0_eq : g0 = S.base.metric 0
  T_linear : ∀ (a b : ℝ) (h k : InitialTensor M),
    Tfun (a • h + b • k) = a * Tfun h + b * Tfun k
  L_linear : ∀ (a b : ℝ) (h k : InitialTensor M),
    Lfun (a • h + b • k) = a * Lfun h + b * Lfun k
  c_linear : ∀ (a b : ℝ) (h k : InitialTensor M),
    cfun (a • h + b • k) = a * cfun h + b * cfun k
  T_continuous : IsContinuousInitialFunctional g0 Tfun
  L_continuous : IsContinuousInitialFunctional g0 Lfun
  c_continuous : IsContinuousInitialFunctional g0 cfun
  L_nonzero : Lfun ≠ 0
  T_time : Tfun (metricAsTensor (S.base.metric 0)) = T
  T_translation : Tfun ((2 : ℝ) • metricRicci (I := I3) (M := M) (S.base.metric 0)) = 1
  L_time : Lfun (metricAsTensor (S.base.metric 0)) = 0
  L_translation : Lfun ((2 : ℝ) • metricRicci (I := I3) (M := M) (S.base.metric 0)) = 0
  /-- Both functionals vanish on Lie derivatives `ℒ_Y g(0)` (`paper:13293`). -/
  T_lie : ∀ (Y : Cₛ^∞⟮I3; M3, (TangentSpace I3 : M → Type _)⟯) (hY : InitialTensor M),
    (∀ (x : M) (u w : TangentSpace I3 x),
      hY x (vec2 u w) =
        DifferentialGeometry.RicciFlow.Linearized.brendleH (I := I3) (S.base.metric 0) Y x u w) →
    Tfun hY = 0
  L_lie : ∀ (Y : Cₛ^∞⟮I3; M3, (TangentSpace I3 : M → Type _)⟯) (hY : InitialTensor M),
    (∀ (x : M) (u w : TangentSpace I3 x),
      hY x (vec2 u w) =
        DifferentialGeometry.RicciFlow.Linearized.brendleH (I := I3) (S.base.metric 0) Y x u w) →
    Lfun hY = 0
  /-- Smooth symmetric divergence-free `L²(g(0))` representative for `𝓣`
  (`paper/generic-type-i.tex:13294--13295`): `𝓣(h) = ⟨A_T, h⟩_{L²(g(0))}` on every smooth
  symmetric initial two-tensor field `h`. -/
  T_l2_rep : ∃ (AT : Tensor0SBundle.Tensor0SField (𝕜 := ℝ) (E := M3) (H := M3)
      (I := I3) (M := M) (n := (∞ : WithTop ℕ∞)) 2),
    (∀ (x : M) (u w : TangentSpace I3 x), AT x (vec2 u w) = AT x (vec2 w u)) ∧
    DifferentialGeometry.RicciFlow.covDiv0SField (I := I3) (S.base.metric 0) AT = 0 ∧
    ∀ (h : Tensor0SBundle.Tensor0SField (𝕜 := ℝ) (E := M3) (H := M3)
      (I := I3) (M := M) (n := (∞ : WithTop ℕ∞)) 2),
      (∀ (x : M) (u w : TangentSpace I3 x), h x (vec2 u w) = h x (vec2 w u)) →
        Tfun (fun x => h x) =
          initialL2Inner (S.base.metric 0) (fun x => AT x) (fun x => h x)
  /-- Smooth symmetric divergence-free `L²(g(0))` representative for `Λ`
  (`paper/generic-type-i.tex:13294--13295`): `Λ(h) = ⟨A_L, h⟩_{L²(g(0))}` on every smooth
  symmetric initial two-tensor field `h`. -/
  L_l2_rep : ∃ (AL : Tensor0SBundle.Tensor0SField (𝕜 := ℝ) (E := M3) (H := M3)
      (I := I3) (M := M) (n := (∞ : WithTop ℕ∞)) 2),
    (∀ (x : M) (u w : TangentSpace I3 x), AL x (vec2 u w) = AL x (vec2 w u)) ∧
    DifferentialGeometry.RicciFlow.covDiv0SField (I := I3) (S.base.metric 0) AL = 0 ∧
    ∀ (h : Tensor0SBundle.Tensor0SField (𝕜 := ℝ) (E := M3) (H := M3)
      (I := I3) (M := M) (n := (∞ : WithTop ℕ∞)) 2),
      (∀ (x : M) (u w : TangentSpace I3 x), h x (vec2 u w) = h x (vec2 w u)) →
        Lfun (fun x => h x) =
          initialL2Inner (S.base.metric 0) (fun x => AL x) (fun x => h x)
  /-- Existence of a smooth **symmetric** divergence-free initial variation `v` with
  `𝓣(v) = 0` and `Λ(v) > 0` (`paper:13296, 13712--13717`, constructed as
  `v = A_Λ - (𝓣(A_Λ)/T) g₀`).  Symmetry is exposed directly in the conclusion so that
  the `L²(g(0))` representation and the `SymmTensor02Field` marking consumer in `Main.lean`
  apply without assuming symmetry separately. -/
  exists_shape : ∃ (vField : Tensor0SBundle.Tensor0SField (𝕜 := ℝ) (E := M3) (H := M3)
      (I := I3) (M := M) (n := (∞ : WithTop ℕ∞)) 2),
    (∀ (x : M) (u w : TangentSpace I3 x), vField x (vec2 u w) = vField x (vec2 w u)) ∧
    DifferentialGeometry.RicciFlow.covDiv0SField (I := I3) (S.base.metric 0) vField = 0 ∧
    Tfun (fun x => vField x) = 0 ∧ 0 < Lfun (fun x => vField x)
  /-- The response limits of `paper:13300--13302`, for the explicit coefficients. -/
  timeCoeff_tendsto : ∀ {v : InitialTensor M} (W : LinRicDeTurckSolution (S := S) v),
    Tendsto (fun s : ℝ => Real.exp (-s) * earlySeedTimeCoeff (S := S) charts W s) atTop
      (𝓝 (Tfun v))
  shapeCoeff_tendsto : ∀ {v : InitialTensor M} (W : LinRicDeTurckSolution (S := S) v),
    Tendsto (fun s : ℝ =>
      Real.exp (-(earlyLambda tangent) * s) *
        earlySeedShapeCoeff (S := S) tangent charts W s) atTop (𝓝 (Lfun v))
  /-- On a reflected axis, the `dx²`-projection coefficient of `e^{-λs} v_s(K_h)`
  converges to `cfun v` (`paper/generic-type-i.tex:13308`). -/
  cCoeff_tendsto : tangent = .reflected →
    ∀ {v : InitialTensor M} (W : LinRicDeTurckSolution (S := S) v),
      Tendsto (fun s : ℝ =>
        Real.exp (-(earlyLambda tangent) * s) *
          earlySeedCCoeff (earlySeedV
            (scaledChartMetric (charts.chart s)
              (S.base.metric (T - Real.exp (-s))) s) (charts.cutoff s)
            (earlySeedPullbackOf (S := S) W.toSolvesLichnerowiczHeat
              (charts.chart s) s)))
        atTop (𝓝 (cfun v))
  /-- Common chart onset after which both uniform linear estimates hold for every solution
  (`paper/generic-type-i.tex:13316--13321`), satisfying `e^{-onset} ≤ T` so that every
  rescaled time `s ≥ onset` evaluates the flow at a valid time `T - e^{-s} ∈ [0, T)`. -/
  onset : ℝ
  onset_valid : Real.exp (-onset) ≤ T
  /-- Uniform rate `ω₁(s) → 0` for the strong normalized response convergence of
  `paper:13319`. -/
  uniformRate : ℝ → ℝ
  uniformRate_nonneg : ∀ s : ℝ, 0 ≤ uniformRate s
  uniformRate_tendsto : Tendsto uniformRate atTop (𝓝 0)
  /-- The strong tensor estimate of `paper:13314--13319`:
  `‖e^{-λs} v_s(K_h) - Y(v)‖_H ≤ ω₁(s) ‖v‖_{C⁰}` for **all** `s ≥ onset` and **every**
  linearized solution `W` (with the common onset outside the quantifier over solutions). -/
  shape_tensor_uniform : ∀ s : ℝ, onset ≤ s →
    ∀ {v : InitialTensor M} (W : LinRicDeTurckSolution (S := S) v),
      ENNReal.ofReal (earlySeedL2Norm (fun y =>
        Real.exp (-(earlyLambda tangent) * s) •
            (earlySeedV
              (scaledChartMetric (charts.chart s)
                (S.base.metric (T - Real.exp (-s))) s) (charts.cutoff s)
              (earlySeedPullbackOf (S := S) W.toSolvesLichnerowiczHeat
                (charts.chart s) s)) y -
          earlySeedShapeLimit tangent Lfun cfun v y)) ≤
        ENNReal.ofReal (uniformRate s) * c0NormAt g0 v
  /-- Local joint spacetime smoothness of `charts.chart` on an open neighborhood of the
  late cutoff support `{(s, y) | onset ≤ s ∧ |y.2| ≤ s ^ charts.m0}`
  (`paper/generic-type-i.tex:9517, 13181`), matching `HasUniformReferenceChartBounds`.  No
  global joint smoothness on all of `ℝ × Sec10Cyl` is assumed. -/
  charts_local_smooth : ∃ U : Set (ℝ × Sec10Cyl), IsOpen U ∧
    {p : ℝ × Sec10Cyl | onset ≤ p.1 ∧ p.2 ∈ tube (p.1 ^ charts.m0)} ⊆ U ∧
    SmoothChartFamilyOn charts.chart U
  /-- The unit-interval `L²([j,j+1];V)` estimate of `paper:13320--13321`, stated with the
  nonnegative extended Lebesgue integral `earlySeedUnitIntervalEnergySq` in `ℝ≥0∞` so that
  non-integrable integrands evaluate to `⊤` (never `0` via `intervalIntegral.integral_undef`)
  and finite `c0NormAt g0 v` forces a strictly finite `L²([j,j+1]; V)` energy. -/
  unitConstant : ℝ
  unitConstant_nonneg : 0 ≤ unitConstant
  unit_interval_uniform : ∀ j : ℤ, onset ≤ (j : ℝ) →
    ∀ {v : InitialTensor M} (W : LinRicDeTurckSolution (S := S) v),
      earlySeedUnitIntervalEnergySq (S := S) charts W j ≤
        (ENNReal.ofReal (unitConstant * Real.exp (earlyLambda tangent * (j : ℝ))) *
          c0NormAt g0 v) ^ 2

/-- Every rescaled time `s ≥ D.onset` evaluates the flow at a valid time `T - e^{-s} ∈ [0, T)`. -/
theorem ProperEarlySeedData.rescaled_time_mem_Ico
    {S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ} {z : TerminalKernel (S := S) (K := K)}
    (D : ProperEarlySeedData (M := M) (S := S) K z) {s : ℝ} (hs : D.onset ≤ s) :
    T - Real.exp (-s) ∈ Set.Ico 0 T :=
  earlySeed_rescaled_time_mem_Ico D.onset_valid hs

/-- Every time `s ∈ [j, j + 1]` in a unit interval with `D.onset ≤ j` evaluates the flow at
a valid time `T - e^{-s} ∈ [0, T)`. -/
theorem ProperEarlySeedData.unit_interval_rescaled_time_mem_Ico
    {S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ} {z : TerminalKernel (S := S) (K := K)}
    (D : ProperEarlySeedData (M := M) (S := S) K z)
    {j : ℤ} (hj : D.onset ≤ (j : ℝ)) {s : ℝ} (hs : s ∈ Set.Icc (j : ℝ) ((j : ℝ) + 1)) :
    T - Real.exp (-s) ∈ Set.Ico 0 T :=
  earlySeed_rescaled_time_mem_Ico D.onset_valid (hj.trans hs.1)

/-- For any initial tensor `v` with finite `C⁰` norm (`c0NormAt D.g0 v < ⊤`),
`unit_interval_uniform` forces the extended unit-interval `L²([j, j+1]; V)` energy squared
`earlySeedUnitIntervalEnergySq` to be strictly finite (`< ⊤`). -/
theorem ProperEarlySeedData.unit_interval_energy_lt_top
    {S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ} {z : TerminalKernel (S := S) (K := K)}
    (D : ProperEarlySeedData (M := M) (S := S) K z)
    {j : ℤ} (hj : D.onset ≤ (j : ℝ))
    {v : InitialTensor M} (hv : c0NormAt D.g0 v < ⊤)
    (W : LinRicDeTurckSolution (S := S) v) :
    earlySeedUnitIntervalEnergySq (S := S) D.charts W j < ⊤ :=
  lt_of_le_of_lt (D.unit_interval_uniform j hj W)
    (ENNReal.pow_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hv))

/-- Continuity of the frame evaluations of the model spherical profile `e_0 = g_S = ḡ - dx²`. -/
lemma earlySeedE0_eval_frame_continuous (I : Fin 2 → Fin 4) :
    Continuous (fun y : Sec10Cyl => earlySeedE0 y (fun r => earlySeedFrame (I r) y)) := by
  have h1 : Continuous (fun y : Sec10Cyl =>
      Tensor0SBundle.metricTensorField (I := Sec10CylModel) (M := Sec10Cyl)
        cylinderModelMetric y (fun r => earlySeedFrame (I r) y)) := by
    rw [continuous_iff_continuousAt]
    intro y
    exact (DifferentialGeometry.Tensor0SBundle.tensor0SField_eval_smooth_slots_contMDiffAt
      (Tensor0SBundle.metricTensorField (I := Sec10CylModel) (M := Sec10Cyl) cylinderModelMetric)
      (fun r => earlySeedFrame (I r)) y).continuousAt
  have h2 : Continuous (fun y : Sec10Cyl =>
      earlySeedDx2 y (fun r => earlySeedFrame (I r) y)) := by
    have hconst : (fun y : Sec10Cyl => earlySeedDx2 y (fun r => earlySeedFrame (I r) y)) =
        fun _ => (if I 0 = 3 then (1 : ℝ) else 0) * (if I 1 = 3 then (1 : ℝ) else 0) := by
      funext y
      change Tensor0SBundle.metricTensorField (I := 𝓘(ℝ, ℝ)) (M := ℝ)
          (euclideanMetric (E := ℝ)) y.2
          (fun r : Fin 2 =>
            mfderiv Sec10CylModel 𝓘(ℝ, ℝ) (fun z : Sec10Cyl => z.2) y
              (earlySeedFrame (I r) y)) = _
      have hm : ∀ r : Fin 2,
          mfderiv Sec10CylModel 𝓘(ℝ, ℝ) (fun z : Sec10Cyl => z.2) y (earlySeedFrame (I r) y) =
            if I r = 3 then 1 else 0 := by
        intro r
        rw [mfderiv_snd]
        exact earlySeedFrame_snd (I r) y
      rw [Tensor0SBundle.metricTensorField_apply, hm 0, hm 1]
      change inner ℝ (if I 0 = 3 then (1 : ℝ) else 0) (if I 1 = 3 then (1 : ℝ) else 0) = _
      simp [mul_comm]
    rw [hconst]
    exact continuous_const
  exact h1.sub h2

private lemma earlySeedToSobolevV_sub_smul_and_memLp (q : Sec10CylinderQuotient)
    (F1 F2 : EarlySeedCylField 2) (c : ℝ)
    (hS1 : IsSymmetricCylField F1) (hI1 : IsQuotientInvariantCylField q F1)
    (hM1 : MemLp (earlySeedVRep F1) 2 cylinderGaussianMeasure)
    (hS2 : IsSymmetricCylField F2) (hI2 : IsQuotientInvariantCylField q F2)
    (hM2 : MemLp (earlySeedVRep F2) 2 cylinderGaussianMeasure) :
    IsSymmetricCylField (F1 - c • F2) ∧
    IsQuotientInvariantCylField q (F1 - c • F2) ∧
    MemLp (earlySeedVRep (F1 - c • F2)) 2 cylinderGaussianMeasure ∧
    earlySeedToSobolevV q (F1 - c • F2) =
      earlySeedToSobolevV q F1 - c • earlySeedToSobolevV q F2 := by
  have hS2s := isSymmetricCylField_smul c hS2
  have hI2s := isQuotientInvariantCylField_smul c hI2
  have hM2s : MemLp (earlySeedVRep (c • F2)) 2 cylinderGaussianMeasure := by
    rw [show earlySeedVRep (c • F2) = fun y => c • earlySeedVRep F2 y from
      funext (earlySeedVRep_smul c F2)]
    exact hM2.const_smul c
  have hSsub := isSymmetricCylField_sub hS1 hS2s
  have hIsub := isQuotientInvariantCylField_sub hI1 hI2s
  have hMsub : MemLp (earlySeedVRep (F1 - c • F2)) 2 cylinderGaussianMeasure := by
    rw [show earlySeedVRep (F1 - c • F2) = fun y => earlySeedVRep F1 y - earlySeedVRep (c • F2) y
      from funext (earlySeedVRep_sub F1 (c • F2))]
    exact hM1.sub hM2s
  refine ⟨hSsub, hIsub, hMsub, ?_⟩
  rw [earlySeedToSobolevV_sub q F1 (c • F2) hS1 hI1 hM1 hS2s hI2s hM2s,
    earlySeedToSobolevV_smul q c F2 hS2 hI2 hM2]

omit [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M] [T2Space M] [T3Space M] in
/-- Pulling back any `(0,2)`-tensor on `M` along a chart `C` with `C.quotient = q` yields a
`q`-invariant cylinder `(0,2)`-tensor field. -/
private lemma mpullback_sec10CylChart_quotientInvariant
    (C : Sec10CylChart M) (q : Sec10CylinderQuotient) (hq : C.quotient = q)
    (α : (x : M) → Tensor02At (I := I3) x) (c : ℝ) (B : EarlySeedField 2)
    (hB : ∀ y : Sec10Cyl, B y = c • TensorLieDeriv.mpullbackTensor0S
      (I := Sec10CylModel) (M := Sec10Cyl) (I' := I3) (M' := M) C.toFun α y) :
    IsQuotientInvariantCylField q B := by
  intro y v
  have hact_eq : C.toFun ∘ q.act = C.toFun := by
    funext z
    rw [Function.comp_apply, ← hq]
    exact C.equivariant z
  have hcomp_d : mfderiv Sec10CylModel I3 (C.toFun ∘ q.act) y =
      mfderiv Sec10CylModel I3 C.toFun (q.act y) ∘L
        mfderiv Sec10CylModel Sec10CylModel q.act y :=
    mfderiv_comp (I := Sec10CylModel) (I' := Sec10CylModel) (I'' := I3) y
      (C.smooth.mdifferentiableAt (by simp))
      ((sec10Quotient_act_contMDiff q).mdifferentiableAt (by simp))
  have hmf_eq : ∀ (f g : Sec10Cyl → M), g = f →
      α (g y) (fun i => mfderiv Sec10CylModel I3 g y (v i)) =
      α (f y) (fun i => mfderiv Sec10CylModel I3 f y (v i)) := by
    intro f g hfg
    subst hfg
    rfl
  change B (q.act y) (fun i => mfderiv Sec10CylModel Sec10CylModel q.act y (v i)) = B y v
  rw [hB (q.act y), hB y]
  change c * α (C.toFun (q.act y))
      (fun i => mfderiv Sec10CylModel I3 C.toFun (q.act y)
        (mfderiv Sec10CylModel Sec10CylModel q.act y (v i))) =
    c * α (C.toFun y) (fun i => mfderiv Sec10CylModel I3 C.toFun y (v i))
  congr 1
  have hvec : (fun i : Fin 2 =>
      mfderiv Sec10CylModel I3 C.toFun (q.act y)
        (mfderiv Sec10CylModel Sec10CylModel q.act y (v i))) =
      fun i : Fin 2 => mfderiv Sec10CylModel I3 (C.toFun ∘ q.act) y (v i) := by
    funext i
    exact (congrArg (fun L => L (v i)) hcomp_d).symm
  rw [hvec]
  exact hmf_eq C.toFun (C.toFun ∘ q.act) hact_eq

omit [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M] [T3Space M] in
/-- Naturality of `metricRicci` under `scaledChartMetric`: `Ric(e^s F^* g) = F^* Ric(g)`. -/
private lemma metricRicci_scaledChartMetric_eq_pullback
    (C : Sec10CylChart M) (g : SmoothRiemannianMetric I3 M) (s : ℝ) (y : Sec10Cyl) :
    metricRicci (I := Sec10CylModel) (M := Sec10Cyl) (scaledChartMetric C g s) y =
      TensorLieDeriv.mpullbackTensor0S (I := Sec10CylModel) (M := Sec10Cyl)
        (I' := I3) (M' := M) C.toFun (fun x => metricRicci (I := I3) (M := M) g x) y := by
  ext v
  have hvec : v = vec2 (v 0) (v 1) := by
    funext i; fin_cases i <;> rfl
  rw [hvec]
  change metricRicciAt (I := Sec10CylModel) (M := Sec10Cyl) (scaledChartMetric C g s) y
      (vec2 (v 0) (v 1)) = _
  rw [scaledChartMetric, DifferentialGeometry.Geometry.Curvature.metricRicciAt_scaleMetric,
    DifferentialGeometry.metricRicciAt_apply_eq_ricciTensor]
  change DifferentialGeometry.Geometry.Curvature.ricciTensor
      (I := Sec10CylModel) (localPullMetric (I := Sec10CylModel) (J := I3) g C.toFun C.localDiff)
      y (v 0) (v 1) = _
  rw [DifferentialGeometry.Geometry.Curvature.ricciTensor_localPull
    (I := Sec10CylModel) (J := I3) g C.toFun C.localDiff y (v 0) (v 1),
    ← DifferentialGeometry.metricRicciAt_apply_eq_ricciTensor]
  change metricRicciAt (I := I3) g (C.toFun y)
      (vec2 ((mfderiv Sec10CylModel I3 C.toFun y) (v 0))
            ((mfderiv Sec10CylModel I3 C.toFun y) (v 1))) =
    metricRicciAt (I := I3) g (C.toFun y)
      (fun i : Fin 2 => (mfderiv Sec10CylModel I3 C.toFun y) (vec2 (v 0) (v 1) i))
  congr 1
  funext i; fin_cases i <;> rfl

omit [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M] [T2Space M] [T3Space M] in
/-- Expansion of any tangent vector `v : TangentSpace I3 x` (`x ∈ (chartAt M3 x0).source`) in
the coordinate frame `chartBasisVecFiber (I := I3) x0 a x` (`a : Fin 3`). -/
private lemma tangent_eq_sum_chartBasisVecFiber (x0 x : M)
    (hx : x ∈ (chartAt M3 x0).source) (v : TangentSpace I3 x) :
    v = ∑ a : Fin (Module.finrank ℝ M3),
      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis M3).repr
        (mfderiv I3 𝓘(ℝ, M3) (extChartAt I3 x0) x v) a •
      DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I3) x0 a x := by
  let e := trivializationAt M3 (TangentSpace I3) x0
  have hx_base : x ∈ e.baseSet := hx
  have hmf_eq : mfderiv I3 𝓘(ℝ, M3) (extChartAt I3 x0) x v =
      e.continuousLinearMapAt ℝ x v :=
    (congrArg (fun L => L v)
      (TangentBundle.continuousLinearMapAt_trivializationAt (I := I3) hx)).symm
  rw [hmf_eq]
  have hsum_e : e.continuousLinearMapAt ℝ x v =
      ∑ a : Fin (Module.finrank ℝ M3),
        (DifferentialGeometry.Tensor.Coordinates.chartModelBasis M3).repr
          (e.continuousLinearMapAt ℝ x v) a •
        DifferentialGeometry.Tensor.Coordinates.chartModelBasis M3 a :=
    ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis M3).sum_repr _).symm
  calc v = e.symmL ℝ x (e.continuousLinearMapAt ℝ x v) :=
        (e.symmL_continuousLinearMapAt hx_base v).symm
    _ = e.symmL ℝ x (∑ a : Fin (Module.finrank ℝ M3),
          (DifferentialGeometry.Tensor.Coordinates.chartModelBasis M3).repr
            (e.continuousLinearMapAt ℝ x v) a •
          DifferentialGeometry.Tensor.Coordinates.chartModelBasis M3 a) := by
          rw [← hsum_e]
    _ = ∑ a : Fin (Module.finrank ℝ M3),
          (DifferentialGeometry.Tensor.Coordinates.chartModelBasis M3).repr
            (e.continuousLinearMapAt ℝ x v) a •
          DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I3) x0 a x := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [map_smul]
          rfl

/-- Spatial derivative along `earlySeedFrame i` of a jointly `C^∞` spacetime function on an open
subset `W ⊆ ℝ × Sec10Cyl` is again jointly `C^∞` on `W`. -/
private lemma contMDiffOn_spatial_mvfderiv_earlySeedFrame
    {W : Set (ℝ × Sec10Cyl)} (hW : IsOpen W)
    {f : ℝ × Sec10Cyl → ℝ}
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod Sec10CylModel) 𝓘(ℝ, ℝ) ∞ f W)
    (i : Fin 4) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod Sec10CylModel) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × Sec10Cyl =>
        mvfderiv (I := Sec10CylModel) (fun z : Sec10Cyl => f (p.1, z)) p.2 (earlySeedFrame i p.2))
      W := by
  intro p0 hp0
  rcases p0 with ⟨s0, y0⟩
  let eC := extChartAt Sec10CylModel y0
  let trivC := trivializationAt CylinderModelSpace (TangentSpace Sec10CylModel) y0
  let Wloc : Set (ℝ × Sec10Cyl) := W ∩ (Set.univ ×ˢ eC.source)
  have hWloc_open : IsOpen Wloc :=
    hW.inter (isOpen_univ.prod (isOpen_extChartAt_source y0))
  have hp0_Wloc : (s0, y0) ∈ Wloc := ⟨hp0, ⟨trivial, mem_extChartAt_source y0⟩⟩
  let U : Set (ℝ × CylinderModelSpace) :=
    (Set.univ ×ˢ eC.target) ∩ (fun q : ℝ × CylinderModelSpace => (q.1, eC.symm q.2)) ⁻¹' Wloc
  have hU_open : IsOpen U := by
    have hinv_cont : ContinuousOn (fun q : ℝ × CylinderModelSpace => (q.1, eC.symm q.2))
        (Set.univ ×ˢ eC.target) :=
      continuousOn_fst.prodMk
        ((continuousOn_extChartAt_symm y0).comp continuousOn_snd (fun _ h => h.2))
    exact hinv_cont.isOpen_inter_preimage
      (isOpen_univ.prod (isOpen_extChartAt_target y0)) hWloc_open
  let floc : ℝ × CylinderModelSpace → ℝ := fun q => f (q.1, eC.symm q.2)
  have hfloc_sm : ContDiffOn ℝ ∞ floc U := by
    have hsm_M : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, CylinderModelSpace)) 𝓘(ℝ, ℝ) ∞ floc U := by
      intro q hq
      have hsymm_at : ContMDiffAt 𝓘(ℝ, CylinderModelSpace) Sec10CylModel ∞ eC.symm q.2 :=
        (contMDiffOn_extChartAt_symm (I := Sec10CylModel) (n := ∞) y0).contMDiffAt
          ((isOpen_extChartAt_target y0).mem_nhds hq.1.2)
      have hmap : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, CylinderModelSpace))
          (𝓘(ℝ, ℝ).prod Sec10CylModel) ∞
          (fun r : ℝ × CylinderModelSpace => (r.1, eC.symm r.2)) q :=
        contMDiffAt_fst.prodMk (hsymm_at.comp q contMDiffAt_snd)
      have hf_at : ContMDiffAt (𝓘(ℝ, ℝ).prod Sec10CylModel) 𝓘(ℝ, ℝ) ∞ f (q.1, eC.symm q.2) :=
        (hf (q.1, eC.symm q.2) hq.2.1).contMDiffAt (hW.mem_nhds hq.2.1)
      exact (hf_at.comp q hmap).contMDiffWithinAt
    have hsm_M' : ContMDiffOn 𝓘(ℝ, ℝ × CylinderModelSpace) 𝓘(ℝ, ℝ) ∞ floc U := by
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact hsm_M
    exact contMDiffOn_iff_contDiffOn.1 hsm_M'
  have hdf_sm : ContDiffOn ℝ ∞ (fderiv ℝ floc) U :=
    ((contDiffOn_succ_iff_fderiv_of_isOpen hU_open).mp (by simpa using hfloc_sm)).2.2
  let Xloc : Sec10Cyl → CylinderModelSpace := fun y =>
    trivC.continuousLinearMapAt ℝ y (earlySeedFrame i y)
  have hXloc_sm : ContMDiffOn Sec10CylModel 𝓘(ℝ, CylinderModelSpace) ∞ Xloc eC.source := by
    have hsrc : eC.source = trivC.baseSet := by
      rw [extChartAt_source]
      rfl
    rw [hsrc]
    have hsec := (trivC.contMDiffOn_section_baseSet_iff (IB := Sec10CylModel) (n := ∞)
      (s := fun y => earlySeedFrame i y)).mp ((earlySeedFrame i).contMDiff.contMDiffOn)
    refine hsec.congr fun y hy => ?_
    change trivC.continuousLinearMapAt ℝ y (earlySeedFrame i y) =
      (trivC ⟨y, earlySeedFrame i y⟩).2
    rw [Trivialization.continuousLinearMapAt_apply,
      trivC.coe_linearMapAt_of_mem hy]
  have heval_sm : ContMDiffOn (𝓘(ℝ, ℝ).prod Sec10CylModel) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × Sec10Cyl => fderiv ℝ floc (p.1, eC p.2) (0, Xloc p.2)) Wloc := by
    have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod Sec10CylModel)
        𝓘(ℝ, (ℝ × CylinderModelSpace) →L[ℝ] ℝ) ∞
        (fun p : ℝ × Sec10Cyl => fderiv ℝ floc (p.1, eC p.2)) Wloc := by
      have hdf_M' : ContMDiffOn 𝓘(ℝ, ℝ × CylinderModelSpace)
          𝓘(ℝ, (ℝ × CylinderModelSpace) →L[ℝ] ℝ) ∞ (fderiv ℝ floc) U :=
        contMDiffOn_iff_contDiffOn.mpr hdf_sm
      have hdf_M : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, CylinderModelSpace))
          𝓘(ℝ, (ℝ × CylinderModelSpace) →L[ℝ] ℝ) ∞ (fderiv ℝ floc) U := by
        rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at hdf_M'
        exact hdf_M'
      refine hdf_M.comp (contMDiffOn_fst.prodMk
        ((contMDiffOn_extChartAt (I := Sec10CylModel) (x := y0)).comp contMDiffOn_snd
          (fun _ h => by simpa [eC, extChartAt_source] using h.2.2))) ?_
      intro p hp
      refine ⟨⟨trivial, eC.map_source hp.2.2⟩, ?_⟩
      change (p.1, eC.symm (eC p.2)) ∈ Wloc
      rw [eC.left_inv hp.2.2]
      exact hp
    have h2 : ContMDiffOn (𝓘(ℝ, ℝ).prod Sec10CylModel)
        𝓘(ℝ, ℝ × CylinderModelSpace) ∞
        (fun p : ℝ × Sec10Cyl => ((0 : ℝ), Xloc p.2)) Wloc := by
      have h2' : ContMDiffOn (𝓘(ℝ, ℝ).prod Sec10CylModel)
          (𝓘(ℝ, ℝ).prod 𝓘(ℝ, CylinderModelSpace)) ∞
          (fun p : ℝ × Sec10Cyl => ((0 : ℝ), Xloc p.2)) Wloc :=
        contMDiffOn_const.prodMk (hXloc_sm.comp contMDiffOn_snd (fun _ h => h.2.2))
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact h2'
    exact h1.clm_apply h2
  have hcongr : ∀ p ∈ Wloc,
      mvfderiv (I := Sec10CylModel) (fun z : Sec10Cyl => f (p.1, z)) p.2 (earlySeedFrame i p.2) =
        fderiv ℝ floc (p.1, eC p.2) (0, Xloc p.2) := by
    intro p hp
    have hp_U : (p.1, eC p.2) ∈ U := by
      refine ⟨⟨trivial, eC.map_source hp.2.2⟩, ?_⟩
      change (p.1, eC.symm (eC p.2)) ∈ Wloc
      rw [eC.left_inv hp.2.2]
      exact hp
    have hfloc_diff : DifferentiableAt ℝ floc (p.1, eC p.2) :=
      (hfloc_sm.contDiffAt (hU_open.mem_nhds hp_U)).differentiableAt (by simp)
    have hslice_eq : (fun z : Sec10Cyl => f (p.1, z)) =ᶠ[𝓝 p.2]
        fun z => floc (p.1, eC z) := by
      filter_upwards [(isOpen_extChartAt_source y0).mem_nhds hp.2.2] with z hz
      simp only [floc, eC.left_inv hz]
    have heC_md : MDifferentiableAt Sec10CylModel 𝓘(ℝ, CylinderModelSpace) eC p.2 :=
      (contMDiffAt_extChartAt' (I := Sec10CylModel) (n := ∞)
        (by simpa [eC, extChartAt_source] using hp.2.2)).mdifferentiableAt (by simp)
    have hpair_md : MDifferentiableAt Sec10CylModel (𝓘(ℝ, ℝ).prod 𝓘(ℝ, CylinderModelSpace))
        (fun z : Sec10Cyl => (p.1, eC z)) p.2 :=
      ((contMDiffAt_const (n := ∞)).mdifferentiableAt (by simp)).prodMk heC_md
    have hfloc_md' : MDifferentiableAt 𝓘(ℝ, ℝ × CylinderModelSpace) 𝓘(ℝ, ℝ) floc (p.1, eC p.2) :=
      hfloc_diff.mdifferentiableAt
    have hfloc_md : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, CylinderModelSpace)) 𝓘(ℝ, ℝ)
        floc (p.1, eC p.2) := by
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at hfloc_md'
      exact hfloc_md'
    have hcomp := mfderiv_comp p.2 hfloc_md hpair_md
    have hmf_congr : mfderiv Sec10CylModel 𝓘(ℝ, ℝ) (fun z : Sec10Cyl => f (p.1, z)) p.2 =
        mfderiv Sec10CylModel 𝓘(ℝ, ℝ) (fun z : Sec10Cyl => floc (p.1, eC z)) p.2 :=
      hslice_eq.mfderiv_eq
    have hfloc_eq : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, CylinderModelSpace)) 𝓘(ℝ, ℝ) floc (p.1, eC p.2) =
        fderiv ℝ floc (p.1, eC p.2) := by
      have hfd := mfderiv_eq_fderiv (𝕜 := ℝ) (E := ℝ × CylinderModelSpace) (E' := ℝ)
        (f := floc) (x := (p.1, eC p.2))
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at hfd
      exact hfd
    have happ := congrArg (fun L => L (earlySeedFrame i p.2)) hcomp
    change (mfderiv Sec10CylModel 𝓘(ℝ, ℝ) (fun z : Sec10Cyl => f (p.1, z)) p.2)
      (earlySeedFrame i p.2) = _
    rw [hmf_congr]
    refine happ.trans ?_
    change (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, CylinderModelSpace)) 𝓘(ℝ, ℝ) floc (p.1, eC p.2))
        ((mfderiv Sec10CylModel (𝓘(ℝ, ℝ).prod 𝓘(ℝ, CylinderModelSpace))
          (fun z : Sec10Cyl => (p.1, eC z)) p.2) (earlySeedFrame i p.2)) = _
    rw [hfloc_eq]
    have hmem_src : p.2 ∈ (chartAt (ModelProd (EuclideanSpace ℝ (Fin 2)) ℝ) y0).source := by
      simpa only [eC, extChartAt_source] using hp.2.2
    have hXeq : mfderiv Sec10CylModel 𝓘(ℝ, CylinderModelSpace) eC p.2 (earlySeedFrame i p.2) =
        Xloc p.2 :=
      (congrArg (fun L => L (earlySeedFrame i p.2))
        (TangentBundle.continuousLinearMapAt_trivializationAt (I := Sec10CylModel) hmem_src)).symm
    have hpair_eq : (mfderiv Sec10CylModel (𝓘(ℝ, ℝ).prod 𝓘(ℝ, CylinderModelSpace))
          (fun z : Sec10Cyl => (p.1, eC z)) p.2) (earlySeedFrame i p.2) = (0, Xloc p.2) := by
      rw [mfderiv_prodMk ((contMDiffAt_const (n := ∞)).mdifferentiableAt (by simp)) heC_md]
      exact Prod.ext (by simp [mfderiv_const]; rfl) hXeq
    exact congrArg (fderiv ℝ floc (p.1, eC p.2)) hpair_eq
  exact ((heval_sm.congr fun p hp => hcongr p hp) (s0, y0) hp0_Wloc).contMDiffAt
    (hWloc_open.mem_nhds hp0_Wloc) |>.contMDiffWithinAt

omit [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M] [T2Space M] [T3Space M] in
/-- **Local spacetime pullback regularity theorem (`s36`)**: given a chart family jointly smooth
on an open spacetime neighborhood `U` (`hC : SmoothChartFamilyOn C U`, `paper:9517`), a smooth
time reparametrization `τ : ℝ → ℝ` mapping `(a, b]` into `(0, T)`, a smooth scale `scale : ℝ → ℝ`,
and a `(0,2)`-tensor family `A` whose local coordinate frame components are jointly `C^∞` on
`(0, T) × (chartAt M3 x0).source`, the ambient jet map `(s, y) ↦ earlySeedVRep (B s) y` of the
scaled pullback `B s = scale s • (C s)^* (A (τ s))` is jointly continuous on
`((a, b] × Sec10Cyl) ∩ U`.  No global smoothness on all of `ℝ × Sec10Cyl` is used. -/
private theorem earlySeedVRep_pullback_continuousOn_of_chartBasisSmooth
    (C : ℝ → Sec10CylChart M)
    (U : Set (ℝ × Sec10Cyl)) (hU_open : IsOpen U) (hC : SmoothChartFamilyOn C U)
    (A : ℝ → (x : M) → Tensor02At (I := I3) x)
    (hA_smooth : ∀ (x0 : M) (i j : Fin (Module.finrank ℝ M3)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I3) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => A p.1 p.2 (vec2
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I3) x0 i p.2)
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I3) x0 j p.2)))
        (Set.Ioo 0 T ×ˢ (chartAt M3 x0).source))
    (τ scale : ℝ → ℝ) (hτ_sm : ContDiff ℝ ∞ τ) (hscale_sm : ContDiff ℝ ∞ scale)
    {a b : ℝ} (hτ_mem : ∀ s ∈ Set.Ioc a b, τ s ∈ Set.Ioo 0 T)
    (B : ℝ → EarlySeedField 2)
    (hB_eq : ∀ s ∈ Set.Ioc a b, ∀ y : Sec10Cyl,
      B s y = scale s • TensorLieDeriv.mpullbackTensor0S
        (I := Sec10CylModel) (M := Sec10Cyl) (I' := I3) (M' := M)
        (C s).toFun (fun x => A (τ s) x) y) :
    ContinuousOn (fun p : ℝ × Sec10Cyl => earlySeedVRep (B p.1) p.2)
      ((Set.Ioc a b ×ˢ (Set.univ : Set Sec10Cyl)) ∩ U) := by
  intro p0 hp0
  rcases p0 with ⟨s0, y0⟩
  let x0 : M := (C s0).toFun y0
  let Vopen : Set (ℝ × Sec10Cyl) :=
    {p | p ∈ U ∧ τ p.1 ∈ Set.Ioo 0 T ∧ (C p.1).toFun p.2 ∈ (chartAt M3 x0).source}
  have hUchart : IsOpen
      (U ∩ (fun p : ℝ × Sec10Cyl => (C p.1).toFun p.2) ⁻¹' (chartAt M3 x0).source) :=
    hC.continuousOn.isOpen_inter_preimage hU_open (chartAt M3 x0).open_source
  have hVopen : IsOpen Vopen := by
    have hEq : Vopen =
        (U ∩ (fun p : ℝ × Sec10Cyl => (C p.1).toFun p.2) ⁻¹' (chartAt M3 x0).source) ∩
          ((fun p : ℝ × Sec10Cyl => τ p.1) ⁻¹' Set.Ioo 0 T) := by
      ext p; simp [Vopen]; tauto
    rw [hEq]
    exact hUchart.inter (isOpen_Ioo.preimage (hτ_sm.continuous.comp continuous_fst))
  have hp0_V : (s0, y0) ∈ Vopen := ⟨hp0.2, hτ_mem s0 hp0.1.1, mem_chart_source M3 x0⟩
  let Φcoord : Fin (Module.finrank ℝ M3) → ℝ × Sec10Cyl → ℝ := fun k p =>
    (DifferentialGeometry.Tensor.Coordinates.chartModelBasis M3).repr
      (extChartAt I3 x0 ((C p.1).toFun p.2)) k
  have hΦ_sm : ∀ k : Fin (Module.finrank ℝ M3),
      ContMDiffOn (𝓘(ℝ, ℝ).prod Sec10CylModel) 𝓘(ℝ, ℝ) ∞ (Φcoord k) Vopen := by
    intro k
    have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod Sec10CylModel) 𝓘(ℝ, M3) ∞
        (fun p : ℝ × Sec10Cyl => extChartAt I3 x0 ((C p.1).toFun p.2)) Vopen := by
      intro p hp
      have hext := contMDiffAt_extChartAt' (I := I3) (n := ∞) hp.2.2
      exact (hext.comp p ((hC p hp.1).contMDiffAt (hU_open.mem_nhds hp.1))).contMDiffWithinAt
    let l : M3 →L[ℝ] ℝ :=
      ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis M3).coord k).toContinuousLinearMap
    exact l.contDiff.contMDiff.comp_contMDiffOn h1
  let cMat : Fin 4 → Fin (Module.finrank ℝ M3) → ℝ × Sec10Cyl → ℝ := fun i k p =>
    mvfderiv (I := Sec10CylModel) (fun z : Sec10Cyl => Φcoord k (p.1, z)) p.2 (earlySeedFrame i p.2)
  have hcMat_sm : ∀ (i : Fin 4) (k : Fin (Module.finrank ℝ M3)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod Sec10CylModel) 𝓘(ℝ, ℝ) ∞ (cMat i k) Vopen :=
    fun i k => contMDiffOn_spatial_mvfderiv_earlySeedFrame hVopen (hΦ_sm k) i
  have hcMat_eq : ∀ p ∈ Vopen, ∀ (i : Fin 4) (k : Fin (Module.finrank ℝ M3)),
      cMat i k p =
        (DifferentialGeometry.Tensor.Coordinates.chartModelBasis M3).repr
          (mfderiv I3 𝓘(ℝ, M3) (extChartAt I3 x0) ((C p.1).toFun p.2)
            (mfderiv Sec10CylModel I3 (C p.1).toFun p.2 (earlySeedFrame i p.2))) k := by
    intro p hp i k
    let l : M3 →L[ℝ] ℝ :=
      ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis M3).coord k).toContinuousLinearMap
    have h1 : MDifferentiableAt Sec10CylModel I3 (C p.1).toFun p.2 :=
      ((C p.1).smooth).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt I3 𝓘(ℝ, M3) (extChartAt I3 x0) ((C p.1).toFun p.2) :=
      (contMDiffAt_extChartAt' (I := I3) (n := ∞) hp.2.2).mdifferentiableAt (by simp)
    have h3 : MDifferentiableAt 𝓘(ℝ, M3) 𝓘(ℝ, ℝ) l (extChartAt I3 x0 ((C p.1).toFun p.2)) :=
      (l.contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp)
    change mfderiv Sec10CylModel 𝓘(ℝ, ℝ) (l ∘ extChartAt I3 x0 ∘ (C p.1).toFun) p.2
      (earlySeedFrame i p.2) = _
    rw [mfderiv_comp p.2 h3 (h2.comp p.2 h1), mfderiv_comp p.2 h2 h1]
    simp only [ContinuousLinearMap.comp_apply]
    rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
    rfl
  let Acomp : Fin (Module.finrank ℝ M3) → Fin (Module.finrank ℝ M3) → ℝ × Sec10Cyl → ℝ :=
    fun ka kb p =>
      A (τ p.1) ((C p.1).toFun p.2) (vec2
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I3) x0 ka
          ((C p.1).toFun p.2))
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I3) x0 kb
          ((C p.1).toFun p.2)))
  have hAcomp_sm : ∀ ka kb : Fin (Module.finrank ℝ M3),
      ContMDiffOn (𝓘(ℝ, ℝ).prod Sec10CylModel) 𝓘(ℝ, ℝ) ∞ (Acomp ka kb) Vopen := by
    intro ka kb
    have hmap : ContMDiffOn (𝓘(ℝ, ℝ).prod Sec10CylModel) (𝓘(ℝ, ℝ).prod I3) ∞
        (fun p : ℝ × Sec10Cyl => (τ p.1, (C p.1).toFun p.2)) Vopen :=
      (hτ_sm.contMDiff.comp contMDiff_fst).contMDiffOn.prodMk (hC.mono fun _ hp => hp.1)
    exact (hA_smooth x0 ka kb).comp hmap fun p hp => ⟨hp.2.1, hp.2.2⟩
  let Btilde : (Fin 2 → Fin 4) → ℝ × Sec10Cyl → ℝ := fun I p =>
    scale p.1 * ∑ ka : Fin (Module.finrank ℝ M3), ∑ kb : Fin (Module.finrank ℝ M3),
      cMat (I 0) ka p * cMat (I 1) kb p * Acomp ka kb p
  have hBtilde_sm : ∀ I : Fin 2 → Fin 4,
      ContMDiffOn (𝓘(ℝ, ℝ).prod Sec10CylModel) 𝓘(ℝ, ℝ) ∞ (Btilde I) Vopen := by
    intro I
    have hsum_sm : ∀ {ι : Type} (s : Finset ι) (F : ι → ℝ × Sec10Cyl → ℝ),
        (∀ a ∈ s, ContMDiffOn (𝓘(ℝ, ℝ).prod Sec10CylModel) 𝓘(ℝ, ℝ) ∞ (F a) Vopen) →
        ContMDiffOn (𝓘(ℝ, ℝ).prod Sec10CylModel) 𝓘(ℝ, ℝ) ∞
          (fun p => ∑ a ∈ s, F a p) Vopen := by
      intro ι s F hF
      induction s using Finset.cons_induction with
      | empty => simpa using contMDiffOn_const
      | cons a s ha ih =>
        have hcons : (fun p => ∑ x ∈ Finset.cons a s ha, F x p) =
            fun p => F a p + ∑ x ∈ s, F x p := by
          funext p; exact Finset.sum_cons ha
        rw [hcons]
        exact (hF a (Finset.mem_cons_self a s)).add
          (ih fun b hb => hF b (Finset.mem_cons_of_mem hb))
    refine (hscale_sm.contMDiff.comp contMDiff_fst).contMDiffOn.mul ?_
    refine hsum_sm Finset.univ _ fun ka _ => hsum_sm Finset.univ _ fun kb _ => ?_
    exact ((hcMat_sm (I 0) ka).mul (hcMat_sm (I 1) kb)).mul (hAcomp_sm ka kb)
  have hBtilde_eq : ∀ p ∈ Vopen, p.1 ∈ Set.Ioc a b → ∀ I : Fin 2 → Fin 4,
      B p.1 p.2 (fun r => earlySeedFrame (I r) p.2) = Btilde I p := by
    intro p hp hs I
    rw [hB_eq p.1 hs p.2]
    change scale p.1 * A (τ p.1) ((C p.1).toFun p.2)
        (fun r : Fin 2 => mfderiv Sec10CylModel I3 (C p.1).toFun p.2 (earlySeedFrame (I r) p.2)) =
      Btilde I p
    dsimp only [Btilde]
    congr 1
    let v0 := mfderiv Sec10CylModel I3 (C p.1).toFun p.2 (earlySeedFrame (I 0) p.2)
    let v1 := mfderiv Sec10CylModel I3 (C p.1).toFun p.2 (earlySeedFrame (I 1) p.2)
    have hv0 : v0 = ∑ ka, cMat (I 0) ka p •
        DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I3) x0 ka
          ((C p.1).toFun p.2) := by
      have h := tangent_eq_sum_chartBasisVecFiber x0 ((C p.1).toFun p.2) hp.2.2 v0
      refine h.trans (Finset.sum_congr rfl fun ka _ => ?_)
      rw [hcMat_eq p hp (I 0) ka]
    have hv1 : v1 = ∑ kb, cMat (I 1) kb p •
        DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I3) x0 kb
          ((C p.1).toFun p.2) := by
      have h := tangent_eq_sum_chartBasisVecFiber x0 ((C p.1).toFun p.2) hp.2.2 v1
      refine h.trans (Finset.sum_congr rfl fun kb _ => ?_)
      rw [hcMat_eq p hp (I 1) kb]
    have hvec : (fun r : Fin 2 =>
        mfderiv Sec10CylModel I3 (C p.1).toFun p.2 (earlySeedFrame (I r) p.2)) = vec2 v0 v1 := by
      funext r; fin_cases r <;> rfl
    rw [hvec, hv0, hv1]
    let T0 : ContinuousMultilinearMap ℝ
        (fun _ : Fin 2 => TangentSpace I3 ((C p.1).toFun p.2)) ℝ :=
      A (τ p.1) ((C p.1).toFun p.2)
    have hlin0 : ∀ {ι : Type} (s : Finset ι)
        (u : ι → TangentSpace I3 ((C p.1).toFun p.2))
        (w : TangentSpace I3 ((C p.1).toFun p.2)),
        T0 (vec2 (∑ k ∈ s, u k) w) = ∑ k ∈ s, T0 (vec2 (u k) w) := by
      intro ι s u w
      induction s using Finset.cons_induction with
      | empty =>
        rw [Finset.sum_empty, Finset.sum_empty]
        exact T0.map_coord_zero 0 rfl
      | cons k s hk ih =>
        rw [Finset.sum_cons, Finset.sum_cons, ← ih]
        have ha : vec2 (u k + ∑ j ∈ s, u j) w =
            Function.update (vec2 0 w) 0 (u k + ∑ j ∈ s, u j) := by
          funext r; fin_cases r <;> rfl
        have hb : Function.update (vec2 0 w) 0 (u k) = vec2 (u k) w := by
          funext r; fin_cases r <;> rfl
        have hc : Function.update (vec2 0 w) 0 (∑ j ∈ s, u j) = vec2 (∑ j ∈ s, u j) w := by
          funext r; fin_cases r <;> rfl
        rw [ha, T0.map_update_add, hb, hc]
    have hlin1 : ∀ {ι : Type} (s : Finset ι)
        (u : TangentSpace I3 ((C p.1).toFun p.2))
        (w : ι → TangentSpace I3 ((C p.1).toFun p.2)),
        T0 (vec2 u (∑ k ∈ s, w k)) = ∑ k ∈ s, T0 (vec2 u (w k)) := by
      intro ι s u w
      induction s using Finset.cons_induction with
      | empty =>
        rw [Finset.sum_empty, Finset.sum_empty]
        exact T0.map_coord_zero 1 rfl
      | cons k s hk ih =>
        rw [Finset.sum_cons, Finset.sum_cons, ← ih]
        have ha : vec2 u (w k + ∑ j ∈ s, w j) =
            Function.update (vec2 u 0) 1 (w k + ∑ j ∈ s, w j) := by
          funext r; fin_cases r <;> rfl
        have hb : Function.update (vec2 u 0) 1 (w k) = vec2 u (w k) := by
          funext r; fin_cases r <;> rfl
        have hc : Function.update (vec2 u 0) 1 (∑ j ∈ s, w j) = vec2 u (∑ j ∈ s, w j) := by
          funext r; fin_cases r <;> rfl
        rw [ha, T0.map_update_add, hb, hc]
    change T0 (vec2 _ _) = _
    rw [hlin0]
    refine Finset.sum_congr rfl fun ka _ => ?_
    have hsm0 : T0 (vec2 (cMat (I 0) ka p •
          DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I3) x0 ka
            ((C p.1).toFun p.2))
        (∑ kb, cMat (I 1) kb p •
          DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I3) x0 kb
            ((C p.1).toFun p.2))) =
        cMat (I 0) ka p * T0 (vec2
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I3) x0 ka
            ((C p.1).toFun p.2))
          (∑ kb, cMat (I 1) kb p •
            DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I3) x0 kb
              ((C p.1).toFun p.2))) := by
      have ha : vec2 (cMat (I 0) ka p •
            DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I3) x0 ka
              ((C p.1).toFun p.2))
          (∑ kb, cMat (I 1) kb p •
            DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I3) x0 kb
              ((C p.1).toFun p.2)) =
          Function.update (vec2
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I3) x0 ka
              ((C p.1).toFun p.2))
            (∑ kb, cMat (I 1) kb p •
              DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I3) x0 kb
                ((C p.1).toFun p.2))) 0
            (cMat (I 0) ka p •
              DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I3) x0 ka
                ((C p.1).toFun p.2)) := by funext r; fin_cases r <;> rfl
      have hb : Function.update (vec2
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I3) x0 ka
              ((C p.1).toFun p.2))
            (∑ kb, cMat (I 1) kb p •
              DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I3) x0 kb
                ((C p.1).toFun p.2))) 0
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I3) x0 ka
              ((C p.1).toFun p.2)) =
          vec2 (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I3) x0 ka
              ((C p.1).toFun p.2))
            (∑ kb, cMat (I 1) kb p •
              DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I3) x0 kb
                ((C p.1).toFun p.2)) := by funext r; fin_cases r <;> rfl
      rw [ha, T0.map_update_smul, hb, smul_eq_mul]
    rw [hsm0, hlin1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun kb _ => ?_
    have hsm1 : T0 (vec2
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I3) x0 ka
          ((C p.1).toFun p.2))
        (cMat (I 1) kb p •
          DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I3) x0 kb
            ((C p.1).toFun p.2))) =
        cMat (I 1) kb p * Acomp ka kb p := by
      have ha : vec2
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I3) x0 ka
            ((C p.1).toFun p.2))
          (cMat (I 1) kb p •
            DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I3) x0 kb
              ((C p.1).toFun p.2)) =
          Function.update (vec2
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I3) x0 ka
              ((C p.1).toFun p.2))
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I3) x0 kb
              ((C p.1).toFun p.2))) 1
            (cMat (I 1) kb p •
              DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I3) x0 kb
                ((C p.1).toFun p.2)) := by funext r; fin_cases r <;> rfl
      have hb : Function.update (vec2
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I3) x0 ka
              ((C p.1).toFun p.2))
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I3) x0 kb
              ((C p.1).toFun p.2))) 1
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I3) x0 kb
              ((C p.1).toFun p.2)) =
          vec2 (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I3) x0 ka
              ((C p.1).toFun p.2))
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I3) x0 kb
              ((C p.1).toFun p.2)) := by funext r; fin_cases r <;> rfl
      rw [ha, T0.map_update_smul, hb, smul_eq_mul]
      rfl
    rw [hsm1]
    ring
  let Dtilde : (Fin 3 → Fin 4) → ℝ × Sec10Cyl → ℝ := fun J p =>
    mvfderiv (I := Sec10CylModel) (fun z : Sec10Cyl => Btilde ![J 1, J 2] (p.1, z)) p.2
        (earlySeedFrame (J 0) p.2) -
      ∑ k : Fin 4, earlySeedFrameConnCoeff (J 0) (J 1) k p.2 * Btilde ![k, J 2] p -
      ∑ k : Fin 4, earlySeedFrameConnCoeff (J 0) (J 2) k p.2 * Btilde ![J 1, k] p
  have hDtilde_cont : ∀ J : Fin 3 → Fin 4, ContinuousOn (Dtilde J) Vopen := by
    intro J
    have h1 := (contMDiffOn_spatial_mvfderiv_earlySeedFrame hVopen
      (hBtilde_sm ![J 1, J 2]) (J 0)).continuousOn
    have h2 : ContinuousOn (fun p : ℝ × Sec10Cyl =>
        ∑ k : Fin 4, earlySeedFrameConnCoeff (J 0) (J 1) k p.2 * Btilde ![k, J 2] p) Vopen :=
      continuousOn_finsetSum _ fun k _ =>
        ((earlySeedFrameConnCoeff_continuous _ _ _).comp continuous_snd).continuousOn.mul
          (hBtilde_sm ![k, J 2]).continuousOn
    have h3 : ContinuousOn (fun p : ℝ × Sec10Cyl =>
        ∑ k : Fin 4, earlySeedFrameConnCoeff (J 0) (J 2) k p.2 * Btilde ![J 1, k] p) Vopen :=
      continuousOn_finsetSum _ fun k _ =>
        ((earlySeedFrameConnCoeff_continuous _ _ _).comp continuous_snd).continuousOn.mul
          (hBtilde_sm ![J 1, k]).continuousOn
    exact (h1.sub h2).sub h3
  have hDtilde_eq : ∀ p ∈ Vopen, p.1 ∈ Set.Ioc a b → ∀ J : Fin 3 → Fin 4,
      metricNabla0S (I := Sec10CylModel) (M := Sec10Cyl) cylinderModelMetric (B p.1) p.2
          (fun r : Fin 3 => earlySeedFrame (J r) p.2) = Dtilde J p := by
    intro p hp hs J
    rw [metricNabla0S_eval_frame_expand (B p.1) p.2 J]
    have hslice_eq :
        (fun z : Sec10Cyl => B p.1 z (fun r : Fin 2 => earlySeedFrame (J r.succ) z)) =ᶠ[𝓝 p.2]
          fun z : Sec10Cyl => Btilde ![J 1, J 2] (p.1, z) := by
      have hopen_z : IsOpen {z : Sec10Cyl | (p.1, z) ∈ Vopen} :=
        hVopen.preimage (continuous_const.prodMk continuous_id)
      filter_upwards [hopen_z.mem_nhds hp] with z hz
      have harg : (fun r : Fin 2 => earlySeedFrame (J r.succ) z) =
          fun r : Fin 2 => earlySeedFrame (![J 1, J 2] r) z := by
        funext r; fin_cases r <;> rfl
      rw [harg]
      exact hBtilde_eq (p.1, z) hz hs ![J 1, J 2]
    have hmv : mvfderiv (I := Sec10CylModel)
          (fun z : Sec10Cyl => B p.1 z (fun r : Fin 2 => earlySeedFrame (J r.succ) z)) p.2
          (earlySeedFrame (J 0) p.2) =
        mvfderiv (I := Sec10CylModel) (fun z : Sec10Cyl => Btilde ![J 1, J 2] (p.1, z)) p.2
          (earlySeedFrame (J 0) p.2) := by
      change (mfderiv Sec10CylModel 𝓘(ℝ, ℝ)
          (fun z : Sec10Cyl => B p.1 z (fun r : Fin 2 => earlySeedFrame (J r.succ) z)) p.2)
          (earlySeedFrame (J 0) p.2) =
        (mfderiv Sec10CylModel 𝓘(ℝ, ℝ)
          (fun z : Sec10Cyl => Btilde ![J 1, J 2] (p.1, z)) p.2)
          (earlySeedFrame (J 0) p.2)
      rw [hslice_eq.mfderiv_eq]
      rfl
    have hs1 : ∀ k : Fin 4,
        B p.1 p.2 ![earlySeedFrame k p.2, earlySeedFrame (J 2) p.2] = Btilde ![k, J 2] p := by
      intro k
      have harg : ![earlySeedFrame k p.2, earlySeedFrame (J 2) p.2] =
          fun r : Fin 2 => earlySeedFrame (![k, J 2] r) p.2 := by
        funext r; fin_cases r <;> rfl
      rw [harg]
      exact hBtilde_eq p hp hs ![k, J 2]
    have hs2 : ∀ k : Fin 4,
        B p.1 p.2 ![earlySeedFrame (J 1) p.2, earlySeedFrame k p.2] = Btilde ![J 1, k] p := by
      intro k
      have harg : ![earlySeedFrame (J 1) p.2, earlySeedFrame k p.2] =
          fun r : Fin 2 => earlySeedFrame (![J 1, k] r) p.2 := by
        funext r; fin_cases r <;> rfl
      rw [harg]
      exact hBtilde_eq p hp hs ![J 1, k]
    simp only [Dtilde, hmv, hs1, hs2]
  let repTilde : ℝ × Sec10Cyl → EarlySeedVFiber := fun p =>
    WithLp.toLp 2
      ((WithLp.toLp 2 fun I : Fin 2 → Fin 4 => Btilde I p),
       (WithLp.toLp 2 fun J : Fin 3 → Fin 4 => Dtilde J p))
  have hrepTilde_cont : ContinuousAt repTilde (s0, y0) := by
    have h1 : ContinuousOn (fun p : ℝ × Sec10Cyl =>
        (WithLp.toLp 2 fun I : Fin 2 → Fin 4 => Btilde I p :
          EuclideanSpace ℝ (Fin 2 → Fin 4))) Vopen :=
      (PiLp.continuous_toLp 2 _).comp_continuousOn
        (continuousOn_pi.mpr fun I => (hBtilde_sm I).continuousOn)
    have h2 : ContinuousOn (fun p : ℝ × Sec10Cyl =>
        (WithLp.toLp 2 fun J : Fin 3 → Fin 4 => Dtilde J p :
          EuclideanSpace ℝ (Fin 3 → Fin 4))) Vopen :=
      (PiLp.continuous_toLp 2 _).comp_continuousOn
        (continuousOn_pi.mpr fun J => hDtilde_cont J)
    have hprod : ContinuousOn repTilde Vopen :=
      ((WithLp.prodContinuousLinearEquiv 2 ℝ
          (EuclideanSpace ℝ (Fin 2 → Fin 4))
          (EuclideanSpace ℝ (Fin 3 → Fin 4))).symm.continuous).comp_continuousOn
        (h1.prodMk h2)
    exact hprod.continuousAt (hVopen.mem_nhds hp0_V)
  refine hrepTilde_cont.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [nhdsWithin_le_nhds (hVopen.mem_nhds hp0_V), self_mem_nhdsWithin] with p hpV hpI
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · apply WithLp.ofLp_injective 2
      funext I
      exact hBtilde_eq p hpV hpI.1.1 I
    · apply WithLp.ofLp_injective 2
      funext J
      exact hDtilde_eq p hpV hpI.1.1 J
  · apply WithLp.ofLp_injective 2
    apply Prod.ext
    · apply WithLp.ofLp_injective 2
      funext I
      exact hBtilde_eq (s0, y0) hp0_V hp0.1.1 I
    · apply WithLp.ofLp_injective 2
      funext J
      exact hDtilde_eq (s0, y0) hp0_V hp0.1.1 J

/-- **Cutoff jet continuity from purely local chart regularity (`s36`)**: if `earlySeedVRep (B s)`
is jointly continuous on `([a, b] × Sec10Cyl) ∩ U` for an open spacetime neighborhood `U` covering
`{(s, y) | s ∈ [a, b] ∧ |y.2| ≤ s ^ m0}`, then the cut-off field `χ_s • B s` (with the standard
scaled cutoff `χ_s(y) = η(y.2 / s ^ m0)`) has globally continuous jet map on `[a, b] × Sec10Cyl`
and vanishes identically for `|y.2| > b ^ m0`. -/
private theorem earlySeedVRep_cutoff_continuousOn_of_local
    (χ : ℝ → Sec10Cyl → ℝ) (hχ_sm : ∀ s, ContMDiff Sec10CylModel 𝓘(ℝ, ℝ) ∞ (χ s))
    (B : ℝ → EarlySeedCylField 2)
    {m0 a b : ℝ} (hm0 : 0 ≤ m0) (ha : 0 < a)
    (U : Set (ℝ × Sec10Cyl)) (hU_open : IsOpen U)
    (hU_cov : ∀ s ∈ Set.Icc a b, ∀ y : Sec10Cyl, y ∈ tube (s ^ m0) → (s, y) ∈ U)
    (hχ_std : ∀ s : ℝ, 0 < s → ∀ y : Sec10Cyl, χ s y = standardCutoffProfile.fn (y.2 / s ^ m0))
    (hB : ContinuousOn (fun p : ℝ × Sec10Cyl => earlySeedVRep (B p.1) p.2)
      ((Set.Icc a b ×ˢ (Set.univ : Set Sec10Cyl)) ∩ U)) :
    ContinuousOn
      (fun p : ℝ × Sec10Cyl => earlySeedVRep
        (Tensor0SBundle.tensor0SFieldSmulByFun (n := (∞ : WithTop ℕ∞))
          (χ p.1) (hχ_sm p.1) (B p.1)) p.2)
      (Set.Icc a b ×ˢ (Set.univ : Set Sec10Cyl)) ∧
    ∀ s ∈ Set.Icc a b, ∀ y : Sec10Cyl, b ^ m0 < |y.2| →
      earlySeedVRep
        (Tensor0SBundle.tensor0SFieldSmulByFun (n := (∞ : WithTop ℕ∞))
          (χ s) (hχ_sm s) (B s)) y = 0 := by
  let F : ℝ → EarlySeedCylField 2 := fun s =>
    Tensor0SBundle.tensor0SFieldSmulByFun (n := (∞ : WithTop ℕ∞)) (χ s) (hχ_sm s) (B s)
  have hs_pos : ∀ s ∈ Set.Icc a b, 0 < s := fun s hs => lt_of_lt_of_le ha hs.1
  have hpow_pos : ∀ s ∈ Set.Icc a b, 0 < s ^ m0 := fun s hs =>
    Real.rpow_pos_of_pos (hs_pos s hs) m0
  have hzero_out : ∀ s ∈ Set.Icc a b, ∀ y : Sec10Cyl, s ^ m0 < |y.2| →
      earlySeedVRep (F s) y = 0 := by
    intro s hs y hy
    have hdiv_gt : 1 < |y.2 / s ^ m0| := by
      rw [abs_div, abs_of_pos (hpow_pos s hs), one_lt_div (hpow_pos s hs)]
      exact hy
    have hχ0 : χ s y = 0 := by
      rw [hχ_std s (hs_pos s hs) y]
      by_contra hne
      exact not_lt_of_ge (standardCutoffProfile.support_in _ hne).le hdiv_gt
    have hχ_fun : χ s = fun z : Sec10Cyl => standardCutoffProfile.fn (z.2 / s ^ m0) :=
      funext (hχ_std s (hs_pos s hs))
    have hdχ0 : ∀ i : Fin 4, mvfderiv (I := Sec10CylModel) (χ s) y (earlySeedFrame i y) = 0 := by
      intro i
      rw [hχ_fun, mvfderiv_standardCutoff_eval_frame m0 s (hs_pos s hs) i y]
      split_ifs
      · rw [deriv_standardCutoffProfile_eq_zero_of_one_lt_abs hdiv_gt, zero_div]
      · rfl
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · apply WithLp.ofLp_injective 2
      funext I
      change χ s y * B s y (fun r => earlySeedFrame (I r) y) = 0
      simp [hχ0]
    · apply WithLp.ofLp_injective 2
      funext J
      change metricNabla0S (I := Sec10CylModel) (M := Sec10Cyl) cylinderModelMetric (F s) y
          (fun r => earlySeedFrame (J r) y) = 0
      rw [metricNabla0S_smulByFun_eval_frame _ _ (B s) y J, hdχ0 (J 0), hχ0]
      simp
  refine ⟨?_, fun s hs y hy => hzero_out s hs y
    (lt_of_le_of_lt (Real.rpow_le_rpow (hs_pos s hs).le hs.2 hm0) hy)⟩
  intro p0 hp0
  rcases p0 with ⟨s0, y0⟩
  let Sdom : Set (ℝ × Sec10Cyl) := Set.Icc a b ×ˢ (Set.univ : Set Sec10Cyl)
  by_cases htub : |y0.2| ≤ s0 ^ m0
  · have hp0_U : (s0, y0) ∈ U := hU_cov s0 hp0.1 y0 htub
    have hB_at : ContinuousWithinAt (fun p : ℝ × Sec10Cyl => earlySeedVRep (B p.1) p.2)
        Sdom (s0, y0) := by
      have hnhds : 𝓝[Sdom ∩ U] (s0, y0) = 𝓝[Sdom] (s0, y0) := by
        rw [Set.inter_comm]
        exact nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (hU_open.mem_nhds hp0_U))
      have h := hB (s0, y0) ⟨hp0, hp0_U⟩
      rw [ContinuousWithinAt, ← hnhds]
      exact h
    have hpow_at : ContinuousWithinAt (fun p : ℝ × Sec10Cyl => p.1 ^ m0) Sdom (s0, y0) :=
      ContinuousWithinAt.rpow_const continuous_fst.continuousWithinAt (Or.inl (hs_pos s0 hp0.1).ne')
    have harg_at : ContinuousWithinAt (fun p : ℝ × Sec10Cyl => p.2.2 / p.1 ^ m0) Sdom (s0, y0) :=
      (continuous_snd.comp continuous_snd).continuousWithinAt.div hpow_at (hpow_pos s0 hp0.1).ne'
    have hη_at : ContinuousWithinAt (fun p : ℝ × Sec10Cyl =>
        standardCutoffProfile.fn (p.2.2 / p.1 ^ m0)) Sdom (s0, y0) :=
      standardCutoffProfile.smooth.continuous.continuousAt.comp_continuousWithinAt harg_at
    have hdη_at : ContinuousWithinAt (fun p : ℝ × Sec10Cyl =>
        deriv standardCutoffProfile.fn (p.2.2 / p.1 ^ m0) / p.1 ^ m0) Sdom (s0, y0) :=
      ((standardCutoffProfile.smooth.continuous_deriv
        (by simp)).continuousAt.comp_continuousWithinAt harg_at).div hpow_at (hpow_pos s0 hp0.1).ne'
    let g1 : ℝ × Sec10Cyl → EuclideanSpace ℝ (Fin 2 → Fin 4) := fun p =>
      WithLp.toLp 2 fun I : Fin 2 → Fin 4 =>
        standardCutoffProfile.fn (p.2.2 / p.1 ^ m0) *
          ((WithLp.ofLp (earlySeedVRep (B p.1) p.2)).1 I)
    let g2 : ℝ × Sec10Cyl → EuclideanSpace ℝ (Fin 3 → Fin 4) := fun p =>
      WithLp.toLp 2 fun J : Fin 3 → Fin 4 =>
        (if J 0 = 3 then deriv standardCutoffProfile.fn (p.2.2 / p.1 ^ m0) / p.1 ^ m0 else 0) *
            ((WithLp.ofLp (earlySeedVRep (B p.1) p.2)).1 (fun r : Fin 2 => J r.succ)) +
          standardCutoffProfile.fn (p.2.2 / p.1 ^ m0) *
            ((WithLp.ofLp (earlySeedVRep (B p.1) p.2)).2 J)
    let g : ℝ × Sec10Cyl → EarlySeedVFiber := fun p => WithLp.toLp 2 (g1 p, g2 p)
    have hg1_at : ContinuousWithinAt g1 Sdom (s0, y0) := by
      refine (PiLp.continuous_toLp 2 _).continuousAt.comp_continuousWithinAt
        (continuousWithinAt_pi.mpr fun I => hη_at.mul ?_)
      have hpr : Continuous (fun v : EarlySeedVFiber =>
          ((WithLp.ofLp v).1 : EuclideanSpace ℝ (Fin 2 → Fin 4)) I) :=
        (EuclideanSpace.proj I).continuous.comp
          (continuous_fst.comp (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous)
      exact hpr.continuousAt.comp_continuousWithinAt hB_at
    have hg2_at : ContinuousWithinAt g2 Sdom (s0, y0) := by
      refine (PiLp.continuous_toLp 2 _).continuousAt.comp_continuousWithinAt
        (continuousWithinAt_pi.mpr fun J => ?_)
      have hpr1 : Continuous (fun v : EarlySeedVFiber =>
          ((WithLp.ofLp v).1 : EuclideanSpace ℝ (Fin 2 → Fin 4)) (fun r : Fin 2 => J r.succ)) :=
        (EuclideanSpace.proj (fun r : Fin 2 => J r.succ)).continuous.comp
          (continuous_fst.comp (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous)
      have hpr2 : Continuous (fun v : EarlySeedVFiber =>
          ((WithLp.ofLp v).2 : EuclideanSpace ℝ (Fin 3 → Fin 4)) J) :=
        (EuclideanSpace.proj J).continuous.comp
          (continuous_snd.comp (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous)
      have hcoef : ContinuousWithinAt (fun p : ℝ × Sec10Cyl =>
          if J 0 = 3 then deriv standardCutoffProfile.fn (p.2.2 / p.1 ^ m0) / p.1 ^ m0 else 0)
          Sdom (s0, y0) := by
        by_cases h3 : J 0 = 3
        · simpa [h3] using hdη_at
        · simpa [h3] using continuousWithinAt_const
      exact (hcoef.mul (hpr1.continuousAt.comp_continuousWithinAt hB_at)).add
        (hη_at.mul (hpr2.continuousAt.comp_continuousWithinAt hB_at))
    have hg_at : ContinuousWithinAt g Sdom (s0, y0) :=
      ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.continuous.continuousAt)
        |>.comp_continuousWithinAt (hg1_at.prodMk hg2_at)
    have hEq : ∀ p ∈ Sdom, earlySeedVRep (F p.1) p.2 = g p := by
      intro p hp
      have hχ_fun : χ p.1 = fun z : Sec10Cyl => standardCutoffProfile.fn (z.2 / p.1 ^ m0) :=
        funext (hχ_std p.1 (hs_pos p.1 hp.1))
      apply WithLp.ofLp_injective 2
      apply Prod.ext
      · apply WithLp.ofLp_injective 2
        funext I
        change χ p.1 p.2 * B p.1 p.2 (fun r => earlySeedFrame (I r) p.2) = _
        rw [hχ_std p.1 (hs_pos p.1 hp.1) p.2]
        rfl
      · apply WithLp.ofLp_injective 2
        funext J
        change metricNabla0S (I := Sec10CylModel) (M := Sec10Cyl) cylinderModelMetric (F p.1) p.2
            (fun r => earlySeedFrame (J r) p.2) = _
        rw [metricNabla0S_smulByFun_eval_frame _ _ (B p.1) p.2 J, hχ_fun,
          mvfderiv_standardCutoff_eval_frame m0 p.1 (hs_pos p.1 hp.1) (J 0) p.2]
        rfl
    exact hg_at.congr (fun p hp => hEq p hp) (hEq (s0, y0) hp0)
  · push Not at htub
    let Wout : Set (ℝ × Sec10Cyl) := {p | 0 < p.1 ∧ p.1 ^ m0 < |p.2.2|}
    have hWout_open : IsOpen Wout := by
      have hpow_cont : ContinuousOn (fun p : ℝ × Sec10Cyl => p.1 ^ m0)
          {p : ℝ × Sec10Cyl | 0 < p.1} :=
        ContinuousOn.rpow_const continuousOn_fst fun p hp => Or.inl (ne_of_gt hp)
      have habs_cont : ContinuousOn (fun p : ℝ × Sec10Cyl => |p.2.2|)
          {p : ℝ × Sec10Cyl | 0 < p.1} :=
        (continuous_abs.comp (continuous_snd.comp continuous_snd)).continuousOn
      have hopen_pos : IsOpen {p : ℝ × Sec10Cyl | 0 < p.1} :=
        isOpen_lt continuous_const continuous_fst
      have hdiff := (habs_cont.sub hpow_cont).isOpen_inter_preimage hopen_pos
        (isOpen_lt (continuous_const (y := (0 : ℝ))) continuous_id)
      convert hdiff using 1
      ext p
      simp [Wout, sub_pos]
    have hp0_W : (s0, y0) ∈ Wout := ⟨hs_pos s0 hp0.1, htub⟩
    refine continuousWithinAt_const.congr_of_eventuallyEq ?_ (hzero_out s0 hp0.1 y0 htub)
    filter_upwards [nhdsWithin_le_nhds (hWout_open.mem_nhds hp0_W), self_mem_nhdsWithin]
      with p hpW hpS
    exact hzero_out p.1 hpS.1 p.2 hpW.2

private lemma continuousOn_integral_of_compact_tube_sec13
    (G : ℝ → Sec10Cyl → ℝ) {a b R : ℝ}
    (hG_cont : ContinuousOn (fun p : ℝ × Sec10Cyl => G p.1 p.2) (Set.Icc a b ×ˢ tube R))
    (hG_supp : ∀ s ∈ Set.Icc a b, ∀ y : Sec10Cyl, R < |y.2| → G s y = 0)
    (hG_cont_s : ∀ s ∈ Set.Icc a b, Continuous (G s)) :
    ContinuousOn (fun s : ℝ => ∫ y : Sec10Cyl, G s y ∂cylinderGaussianMeasure) (Set.Icc a b) := by
  let _ : MeasurableSpace CylinderSphere := sphereMeasurableSpace
  let _ : BorelSpace CylinderSphere := sphereBorelSpace
  obtain ⟨M0, hM0⟩ := (isCompact_Icc.prod (isCompact_tube R)).exists_bound_of_continuousOn hG_cont
  refine MeasureTheory.continuousOn_of_dominated (F := G) (bound := fun _ : Sec10Cyl => max 0 M0)
    (fun s hs => (hG_cont_s s hs).aestronglyMeasurable) ?_ (integrable_const _) ?_
  · intro s hs
    filter_upwards with y
    by_cases hy : |y.2| ≤ R
    · exact (hM0 (s, y) ⟨hs, hy⟩).trans (le_max_right 0 M0)
    · rw [hG_supp s hs y (lt_of_not_ge hy), norm_zero]
      exact le_max_left 0 M0
  · filter_upwards with y
    by_cases hy : |y.2| ≤ R
    · exact hG_cont.comp (continuousOn_id.prodMk continuousOn_const) (fun s hs => ⟨hs, hy⟩)
    · exact (continuousOn_const (c := (0 : ℝ))).congr fun s hs =>
        hG_supp s hs y (lt_of_not_ge hy)

/-- Continuity of `s ↦ earlySeedL2Inner (F s) earlySeedE0` on `[a, b]` directly from joint
continuity of `earlySeedVRep (F s)` on `[a, b] × Sec10Cyl` and compact axial support `|x| ≤ R`. -/
private theorem earlySeedL2Inner_vRep_continuousOn
    (F : ℝ → EarlySeedCylField 2) {a b R : ℝ}
    (hF_cont : ContinuousOn (fun p : ℝ × Sec10Cyl => earlySeedVRep (F p.1) p.2)
      (Set.Icc a b ×ˢ (Set.univ : Set Sec10Cyl)))
    (hF_supp : ∀ s ∈ Set.Icc a b, ∀ y : Sec10Cyl, R < |y.2| → earlySeedVRep (F s) y = 0) :
    ContinuousOn (fun s : ℝ => earlySeedL2Inner (fun y => F s y) earlySeedE0) (Set.Icc a b) := by
  let G : ℝ → Sec10Cyl → ℝ := fun s y =>
    Tensor0SBundle.inner0S (I := Sec10CylModel) (M := Sec10Cyl) cylinderModelMetric y 2
      (F s y) (earlySeedE0 y)
  have hG_eq : ∀ s y, G s y = ∑ I : Fin 2 → Fin 4,
      ((WithLp.ofLp (earlySeedVRep (F s) y)).1 I) *
        earlySeedE0 y (fun r => earlySeedFrame (I r) y) := fun s y =>
    (earlySeedFrame_sum_mul_eq_inner0S y 2 (F s y) (earlySeedE0 y)).symm
  have hG_cont : ContinuousOn (fun p : ℝ × Sec10Cyl => G p.1 p.2)
      (Set.Icc a b ×ˢ tube R) := by
    have hsum : ContinuousOn (fun p : ℝ × Sec10Cyl =>
        ∑ I : Fin 2 → Fin 4,
          ((WithLp.ofLp (earlySeedVRep (F p.1) p.2)).1 I) *
            earlySeedE0 p.2 (fun r => earlySeedFrame (I r) p.2))
        (Set.Icc a b ×ˢ tube R) := by
      refine continuousOn_finsetSum _ fun I _ => ?_
      have hpr : Continuous (fun v : EarlySeedVFiber =>
          ((WithLp.ofLp v).1 : EuclideanSpace ℝ (Fin 2 → Fin 4)) I) :=
        (EuclideanSpace.proj I).continuous.comp
          (continuous_fst.comp (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous)
      exact (hpr.comp_continuousOn (hF_cont.mono fun _ hp => ⟨hp.1, trivial⟩)).mul
        ((earlySeedE0_eval_frame_continuous I).comp continuous_snd).continuousOn
    exact hsum.congr fun p _ => hG_eq p.1 p.2
  have hG_supp : ∀ s ∈ Set.Icc a b, ∀ y : Sec10Cyl, R < |y.2| → G s y = 0 := by
    intro s hs y hy
    rw [hG_eq s y, hF_supp s hs y hy]
    simp
  have hG_cont_s : ∀ s ∈ Set.Icc a b, Continuous (G s) := by
    intro s _
    have hsum : Continuous (fun y : Sec10Cyl =>
        ∑ I : Fin 2 → Fin 4,
          F s y (fun r => earlySeedFrame (I r) y) *
            earlySeedE0 y (fun r => earlySeedFrame (I r) y)) := by
      refine continuous_finsetSum _ fun I _ => ?_
      have hFs : Continuous (fun y : Sec10Cyl => F s y (fun r => earlySeedFrame (I r) y)) := by
        rw [continuous_iff_continuousAt]
        intro y
        exact (Tensor0SBundle.tensor0SField_eval_smooth_slots_contMDiffAt (F s)
          (fun r => earlySeedFrame (I r)) y).continuousAt
      exact hFs.mul (earlySeedE0_eval_frame_continuous I)
    exact hsum.congr fun y => (hG_eq s y).symm
  exact continuousOn_integral_of_compact_tube_sec13 G hG_cont hG_supp hG_cont_s

omit [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M] [T3Space M] in
/-- Joint spacetime smoothness of `S.base.ricci` in local coordinate frames on `(0, T) × M`,
derived directly from `hS : IsSolutionOn (I := I3) S` via `chartRicci_joint`. -/
private lemma solution_ricci_chartBasisSmooth
    {S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    (hS : IsSolutionOn (I := I3) S)
    (x0 : M) (i j : Fin (Module.finrank ℝ M3)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I3) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => S.base.ricci p.1 p.2 (vec2
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I3) x0 i p.2)
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I3) x0 j p.2)))
      (Set.Ioo 0 T ×ˢ (chartAt M3 x0).source) := by
  intro p hp
  have hric := DifferentialGeometry.RicciFlow.chartRicci_joint (I := I3) S hS x0 i j
  have hreg : (RealTimeInterval.closedOpen 0 T hT).regular = Set.Ioo 0 T := rfl
  rw [hreg] at hric
  have htarget_open : IsOpen (extChartAt I3 x0).target := isOpen_extChartAt_target x0
  have hp_mem : (p.1, extChartAt I3 x0 p.2) ∈
      Set.Ioo 0 T ×ˢ interior (extChartAt I3 x0).target := by
    refine ⟨hp.1, ?_⟩
    rw [htarget_open.interior_eq]
    exact (extChartAt I3 x0).map_source (by simpa [extChartAt_source] using hp.2)
  have hcd_at : ContDiffAt ℝ ∞
      (fun q : ℝ × M3 =>
        let x := (extChartAt I3 x0).symm q.2
        S.ricciAt q.1 x (vec2
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I3) x0 i x)
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I3) x0 j x)))
      (p.1, extChartAt I3 x0 p.2) :=
    hric.contDiffAt ((isOpen_Ioo.prod isOpen_interior).mem_nhds hp_mem)
  have hcm_at : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, M3)) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M3 =>
        let x := (extChartAt I3 x0).symm q.2
        S.ricciAt q.1 x (vec2
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I3) x0 i x)
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I3) x0 j x)))
      (p.1, extChartAt I3 x0 p.2) := by
    have hcm_at' : ContMDiffAt 𝓘(ℝ, ℝ × M3) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × M3 =>
          let x := (extChartAt I3 x0).symm q.2
          S.ricciAt q.1 x (vec2
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I3) x0 i x)
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I3) x0 j x)))
        (p.1, extChartAt I3 x0 p.2) :=
      contMDiffAt_iff_contDiffAt.mpr hcd_at
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at hcm_at'
    exact hcm_at'
  have hmap : ContMDiffAt (𝓘(ℝ, ℝ).prod I3) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, M3)) ∞
      (fun q : ℝ × M => (q.1, extChartAt I3 x0 q.2)) p :=
    contMDiffAt_fst.prodMk
      ((contMDiffAt_extChartAt' (I := I3) (n := ∞) hp.2).comp p contMDiffAt_snd)
  have hcomp := hcm_at.comp p hmap
  refine (hcomp.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [((chartAt M3 x0).open_source.preimage continuous_snd).mem_nhds hp.2] with q hq
  have hinv : (extChartAt I3 x0).symm (extChartAt I3 x0 q.2) = q.2 :=
    (extChartAt I3 x0).left_inv (by simpa [extChartAt_source] using hq)
  rw [Function.comp_apply]
  dsimp only
  rw [hinv]
  rfl

/-- **A.e. strong measurability of the true quotient Sobolev trajectory**
`s ↦ earlySeedSobolevTrajectory D.tangent D.charts W s : EarlySeedSobolevV D.tangent`
on `[j, j+1]` (`0 < j`, `D.onset ≤ j`), proved **directly from the Ricci flow hypothesis
`hS : IsSolutionOn (I := I3) S`, the chart family `D.charts`, and the linearized solution `W`**,
with **NO auxiliary `hGeom` hypothesis**. -/
theorem earlySeedSobolevTrajectory_aestronglyMeasurable
    {S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    (hS : IsSolutionOn (I := I3) S)
    {K : M → ℝ → M → ℝ → ℝ} {z : TerminalKernel (S := S) (K := K)}
    (D : ProperEarlySeedData (M := M) (S := S) K z)
    {j : ℤ} (hj_pos : 0 < (j : ℝ)) (hj : D.onset ≤ (j : ℝ))
    {v : InitialTensor M} (W : LinRicDeTurckSolution (S := S) v) :
    AEStronglyMeasurable (earlySeedSobolevTrajectory (S := S) D.tangent D.charts W)
      (volume.restrict (Set.Icc (j : ℝ) ((j : ℝ) + 1))) ∧
    ∀ s ∈ Set.Icc (j : ℝ) ((j : ℝ) + 1),
      ‖earlySeedSobolevTrajectory (S := S) D.tangent D.charts W s‖ₑ ^ 2 =
        earlySeedVNormSqENNReal (earlySeedVField
          (scaledChartMetric (D.charts.chart s)
            (S.base.metric (T - Real.exp (-s))) s) (D.charts.cutoff s)
          (D.charts.cutoff_smooth s) (W.pullbackField (D.charts.chart s) s)) := by
  let A : ℝ → EarlySeedField 2 := fun s => W.pullbackField (D.charts.chart s) s
  let RicF : ℝ → EarlySeedField 2 := fun s =>
    (2 : ℝ) • metricRicci (I := Sec10CylModel) (M := Sec10Cyl)
      (scaledChartMetric (D.charts.chart s) (S.base.metric (T - Real.exp (-s))) s)
  have hτ_sm : ContDiff ℝ ∞ (fun s : ℝ => T - Real.exp (-s)) :=
    contDiff_const.sub (Real.contDiff_exp.comp contDiff_id.neg)
  have hτ_Ioo : ∀ s ∈ Set.Ioc (j : ℝ) ((j : ℝ) + 1), T - Real.exp (-s) ∈ Set.Ioo 0 T := by
    intro s hs
    have hlt_exp : Real.exp (-s) < Real.exp (-D.onset) :=
      Real.exp_lt_exp.mpr (neg_lt_neg (lt_of_le_of_lt hj hs.1))
    have hpos_exp : 0 < Real.exp (-s) := Real.exp_pos (-s)
    exact ⟨by linarith [D.onset_valid], by linarith⟩
  have hW_frame : ∀ (x0 : M) (i k : Fin (Module.finrank ℝ M3)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I3) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => W.h p.1 p.2 (vec2
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I3) x0 i p.2)
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I3) x0 k p.2)))
        (Set.Ioo 0 T ×ˢ (chartAt M3 x0).source) := by
    intro x0 i k
    let e := trivializationAt M3 (TangentSpace I3) x0
    have hfr := e.isLocalFrameOn_localFrame_baseSet I3 (∞ : WithTop ℕ∞)
      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis M3)
    have hcomp := W.frameCompSmooth
      (e.localFrame (DifferentialGeometry.Tensor.Coordinates.chartModelBasis M3)) hfr i k
    refine hcomp.congr fun p hp => ?_
    have h1 := DifferentialGeometry.Tensor.Coordinates.localFrame_eq_chartBasisVec
      (I := I3) x0 hp.2 i
    have h2 := DifferentialGeometry.Tensor.Coordinates.localFrame_eq_chartBasisVec
      (I := I3) x0 hp.2 k
    rw [h1, h2]
  obtain ⟨U, hU_open, hU_cov, hU_sm⟩ := D.charts_local_smooth
  have hA_contIoc : ContinuousOn (fun p : ℝ × Sec10Cyl => earlySeedVRep (A p.1) p.2)
      ((Set.Ioc (j : ℝ) ((j : ℝ) + 1) ×ˢ (Set.univ : Set Sec10Cyl)) ∩ U) :=
    earlySeedVRep_pullback_continuousOn_of_chartBasisSmooth D.charts.chart U hU_open hU_sm
      W.h hW_frame (fun s => T - Real.exp (-s)) (fun s => Real.exp s)
      hτ_sm Real.contDiff_exp hτ_Ioo A
      (fun s _ y => W.pullbackField_eq (D.charts.chart s) s y)
  have hR_contIoc : ContinuousOn (fun p : ℝ × Sec10Cyl => earlySeedVRep (RicF p.1) p.2)
      ((Set.Ioc (j : ℝ) ((j : ℝ) + 1) ×ˢ (Set.univ : Set Sec10Cyl)) ∩ U) :=
    earlySeedVRep_pullback_continuousOn_of_chartBasisSmooth D.charts.chart U hU_open hU_sm
      (fun t x => S.base.ricci t x) (solution_ricci_chartBasisSmooth hS)
      (fun s => T - Real.exp (-s)) (fun _ => (2 : ℝ))
      hτ_sm contDiff_const hτ_Ioo RicF
      (fun s _ y => by
        change (2 : ℝ) • metricRicci (I := Sec10CylModel) (M := Sec10Cyl)
          (scaledChartMetric (D.charts.chart s) (S.base.metric (T - Real.exp (-s))) s) y = _
        rw [metricRicci_scaledChartMetric_eq_pullback]
        rfl)
  have hA_symm : ∀ s ∈ Set.Icc (j : ℝ) ((j : ℝ) + 1), IsSymmetricCylField (A s) := by
    intro s hs y u w
    have ht := D.unit_interval_rescaled_time_mem_Ico hj hs
    rw [show A s y = earlySeedPullback T W.h (D.charts.chart s) s y from
      W.pullbackField_eq (D.charts.chart s) s y]
    change Real.exp s * W.h (T - Real.exp (-s)) ((D.charts.chart s).toFun y)
        (fun i : Fin 2 => mfderiv Sec10CylModel I3 (D.charts.chart s).toFun y (![u, w] i)) =
      Real.exp s * W.h (T - Real.exp (-s)) ((D.charts.chart s).toFun y)
        (fun i : Fin 2 => mfderiv Sec10CylModel I3 (D.charts.chart s).toFun y (![w, u] i))
    congr 1
    have h1 : (fun i : Fin 2 =>
        (mfderiv Sec10CylModel I3 (D.charts.chart s).toFun y) (![u, w] i)) =
        vec2 ((mfderiv Sec10CylModel I3 (D.charts.chart s).toFun y) u)
             ((mfderiv Sec10CylModel I3 (D.charts.chart s).toFun y) w) := by
      funext i; fin_cases i <;> rfl
    have h2 : (fun i : Fin 2 =>
        (mfderiv Sec10CylModel I3 (D.charts.chart s).toFun y) (![w, u] i)) =
        vec2 ((mfderiv Sec10CylModel I3 (D.charts.chart s).toFun y) w)
             ((mfderiv Sec10CylModel I3 (D.charts.chart s).toFun y) u) := by
      funext i; fin_cases i <;> rfl
    rw [h1, h2]
    exact W.symm _ ht _ _ _
  have hA_inv : ∀ s : ℝ, IsQuotientInvariantCylField D.tangent (A s) := fun s =>
    mpullback_sec10CylChart_quotientInvariant (D.charts.chart s) D.tangent
      (D.charts_quotient s) (W.h (T - Real.exp (-s))) (Real.exp s) (A s)
      (W.pullbackField_eq (D.charts.chart s) s)
  have hR_symm : ∀ s : ℝ, IsSymmetricCylField (RicF s) := by
    intro s y u w
    change (2 : ℝ) * metricRicciAt (I := Sec10CylModel) (M := Sec10Cyl)
        (scaledChartMetric (D.charts.chart s) (S.base.metric (T - Real.exp (-s))) s) y ![u, w] =
      (2 : ℝ) * metricRicciAt (I := Sec10CylModel) (M := Sec10Cyl)
        (scaledChartMetric (D.charts.chart s) (S.base.metric (T - Real.exp (-s))) s) y ![w, u]
    congr 1
    have h1 : ![u, w] = vec2 u w := by funext i; fin_cases i <;> rfl
    have h2 : ![w, u] = vec2 w u := by funext i; fin_cases i <;> rfl
    rw [h1, h2,
      DifferentialGeometry.metricRicciAt_apply_eq_ricciTensor,
      DifferentialGeometry.metricRicciAt_apply_eq_ricciTensor]
    exact DifferentialGeometry.Geometry.Curvature.ricciTensor_symm _ y u w
  have hR_inv : ∀ s : ℝ, IsQuotientInvariantCylField D.tangent (RicF s) := fun s =>
    mpullback_sec10CylChart_quotientInvariant (D.charts.chart s) D.tangent
      (D.charts_quotient s) (fun x => S.base.ricci (T - Real.exp (-s)) x) (2 : ℝ) (RicF s)
      (fun y => by
        change (2 : ℝ) • metricRicci (I := Sec10CylModel) (M := Sec10Cyl)
          (scaledChartMetric (D.charts.chart s) (S.base.metric (T - Real.exp (-s))) s) y = _
        rw [metricRicci_scaledChartMetric_eq_pullback]
        rfl)
  have hχ_inv : ∀ (s : ℝ) (y : Sec10Cyl),
      D.charts.cutoff s (D.tangent.act y) = D.charts.cutoff s y := by
    intro s y
    cases D.tangent with
    | product => rfl
    | untwisted => exact D.charts.cutoff_axial s (-y.1, y.2) y rfl
    | reflected =>
      calc D.charts.cutoff s (-y.1, -y.2)
          = D.charts.cutoff s (y.1, -y.2) := D.charts.cutoff_axial s (-y.1, -y.2) (y.1, -y.2) rfl
        _ = D.charts.cutoff s y := D.charts.cutoff_even s y
  have hsupp_all : ∀ s ∈ Set.Icc (j : ℝ) ((j : ℝ) + 1),
      (∀ y : Sec10Cyl, ((j : ℝ) + 1) ^ D.charts.m0 < |y.2| →
        earlySeedVRep
          (earlySeedCutoffField (D.charts.cutoff s) (D.charts.cutoff_smooth s) (A s)) y = 0) ∧
      (∀ y : Sec10Cyl, ((j : ℝ) + 1) ^ D.charts.m0 < |y.2| →
        earlySeedVRep (earlySeedRicciField
          (scaledChartMetric (D.charts.chart s) (S.base.metric (T - Real.exp (-s))) s)
          (D.charts.cutoff s) (D.charts.cutoff_smooth s)) y = 0) := by
    intro s hs
    have hs_pos : 0 < s := lt_of_lt_of_le hj_pos hs.1
    have hpow_le : s ^ D.charts.m0 ≤ ((j : ℝ) + 1) ^ D.charts.m0 :=
      Real.rpow_le_rpow hs_pos.le hs.2 D.charts.hm.le
    have hpow_pos : 0 < s ^ D.charts.m0 := Real.rpow_pos_of_pos hs_pos D.charts.m0
    have hsupp_gen : ∀ (B0 : EarlySeedCylField 2) (y : Sec10Cyl),
        ((j : ℝ) + 1) ^ D.charts.m0 < |y.2| →
        earlySeedVRep (Tensor0SBundle.tensor0SFieldSmulByFun (n := (∞ : WithTop ℕ∞))
          (D.charts.cutoff s) (D.charts.cutoff_smooth s) B0) y = 0 := by
      intro B0 y hy
      have hdiv_gt : 1 < |y.2 / s ^ D.charts.m0| := by
        rw [abs_div, abs_of_pos hpow_pos, one_lt_div hpow_pos]
        exact lt_of_le_of_lt hpow_le hy
      have hχ0 : D.charts.cutoff s y = 0 := by
        rw [D.charts_cutoff_standard s hs_pos y]
        by_contra hne
        exact not_lt_of_ge (standardCutoffProfile.support_in _ hne).le hdiv_gt
      have hχ_fun : D.charts.cutoff s = fun z : Sec10Cyl =>
          standardCutoffProfile.fn (z.2 / s ^ D.charts.m0) :=
        funext (D.charts_cutoff_standard s hs_pos)
      have hdχ0 : ∀ i : Fin 4,
          mvfderiv (I := Sec10CylModel) (D.charts.cutoff s) y (earlySeedFrame i y) = 0 := by
        intro i
        rw [hχ_fun, mvfderiv_standardCutoff_eval_frame D.charts.m0 s hs_pos i y]
        split_ifs
        · rw [deriv_standardCutoffProfile_eq_zero_of_one_lt_abs hdiv_gt, zero_div]
        · rfl
      apply WithLp.ofLp_injective 2
      apply Prod.ext
      · apply WithLp.ofLp_injective 2
        funext I
        change D.charts.cutoff s y * B0 y (fun r => earlySeedFrame (I r) y) = 0
        simp [hχ0]
      · apply WithLp.ofLp_injective 2
        funext J
        change metricNabla0S (I := Sec10CylModel) (M := Sec10Cyl) cylinderModelMetric
            (Tensor0SBundle.tensor0SFieldSmulByFun (n := (∞ : WithTop ℕ∞))
              (D.charts.cutoff s) (D.charts.cutoff_smooth s) B0) y
            (fun r => earlySeedFrame (J r) y) = 0
        rw [metricNabla0S_smulByFun_eval_frame _ _ B0 y J, hdχ0 (J 0), hχ0]
        simp
    exact ⟨fun y hy => hsupp_gen (A s) y hy, fun y hy => hsupp_gen (RicF s) y hy⟩
  have hmem_and_eq : ∀ s ∈ Set.Icc (j : ℝ) ((j : ℝ) + 1),
      IsSymmetricCylField (earlySeedVField
        (scaledChartMetric (D.charts.chart s) (S.base.metric (T - Real.exp (-s))) s)
        (D.charts.cutoff s) (D.charts.cutoff_smooth s) (A s)) ∧
      IsQuotientInvariantCylField D.tangent (earlySeedVField
        (scaledChartMetric (D.charts.chart s) (S.base.metric (T - Real.exp (-s))) s)
        (D.charts.cutoff s) (D.charts.cutoff_smooth s) (A s)) ∧
      MemLp (earlySeedVRep (earlySeedVField
        (scaledChartMetric (D.charts.chart s) (S.base.metric (T - Real.exp (-s))) s)
        (D.charts.cutoff s) (D.charts.cutoff_smooth s) (A s))) 2 cylinderGaussianMeasure ∧
      earlySeedSobolevTrajectory (S := S) D.tangent D.charts W s =
        earlySeedToSobolevV D.tangent
            (earlySeedCutoffField (D.charts.cutoff s) (D.charts.cutoff_smooth s) (A s)) -
          earlySeedACoeff
            (scaledChartMetric (D.charts.chart s) (S.base.metric (T - Real.exp (-s))) s)
            (D.charts.cutoff s) (fun y => A s y) •
          earlySeedToSobolevV D.tangent (earlySeedRicciField
            (scaledChartMetric (D.charts.chart s) (S.base.metric (T - Real.exp (-s))) s)
            (D.charts.cutoff s) (D.charts.cutoff_smooth s)) := by
    intro s hs
    exact earlySeedToSobolevV_sub_smul_and_memLp D.tangent
      (earlySeedCutoffField (D.charts.cutoff s) (D.charts.cutoff_smooth s) (A s))
      (earlySeedRicciField
        (scaledChartMetric (D.charts.chart s) (S.base.metric (T - Real.exp (-s))) s)
        (D.charts.cutoff s) (D.charts.cutoff_smooth s))
      (earlySeedACoeff
        (scaledChartMetric (D.charts.chart s) (S.base.metric (T - Real.exp (-s))) s)
        (D.charts.cutoff s) (fun y => A s y))
      (isSymmetricCylField_smulByFun _ _ (hA_symm s hs))
      (isQuotientInvariantCylField_smulByFun _ _ (hχ_inv s) (hA_inv s))
      (earlySeedVRep_memLp_of_support_in_tube _ (hsupp_all s hs).1)
      (isSymmetricCylField_smulByFun _ _ (hR_symm s))
      (isQuotientInvariantCylField_smulByFun _ _ (hχ_inv s) (hR_inv s))
      (earlySeedVRep_memLp_of_support_in_tube _ (hsupp_all s hs).2)
  constructor
  · have hmeas_Icc_sub : ∀ n : ℕ,
        AEStronglyMeasurable (earlySeedSobolevTrajectory (S := S) D.tangent D.charts W)
          (volume.restrict (Set.Icc ((j : ℝ) + 1 / ((n : ℝ) + 2)) ((j : ℝ) + 1))) := by
      intro n
      let an : ℝ := (j : ℝ) + 1 / ((n : ℝ) + 2)
      let IccN := Set.Icc an ((j : ℝ) + 1)
      have han_pos : 0 < an := by positivity
      have hsub_Ioc : IccN ⊆ Set.Ioc (j : ℝ) ((j : ℝ) + 1) := by
        intro s hs
        have hpos_frac : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        exact ⟨by linarith [hs.1], hs.2⟩
      have hsub_Icc : IccN ⊆ Set.Icc (j : ℝ) ((j : ℝ) + 1) :=
        hsub_Ioc.trans Set.Ioc_subset_Icc_self
      have hU_covN : ∀ s ∈ IccN, ∀ y : Sec10Cyl, y ∈ tube (s ^ D.charts.m0) → (s, y) ∈ U :=
        fun s hs y hy => hU_cov ⟨hj.trans (hsub_Icc hs).1, hy⟩
      have hA_contN : ContinuousOn (fun p : ℝ × Sec10Cyl => earlySeedVRep (A p.1) p.2)
          ((IccN ×ˢ (Set.univ : Set Sec10Cyl)) ∩ U) :=
        hA_contIoc.mono fun p hp => ⟨⟨hsub_Ioc hp.1.1, trivial⟩, hp.2⟩
      have hR_contN : ContinuousOn (fun p : ℝ × Sec10Cyl => earlySeedVRep (RicF p.1) p.2)
          ((IccN ×ˢ (Set.univ : Set Sec10Cyl)) ∩ U) :=
        hR_contIoc.mono fun p hp => ⟨⟨hsub_Ioc hp.1.1, trivial⟩, hp.2⟩
      have hA_cut := earlySeedVRep_cutoff_continuousOn_of_local
        D.charts.cutoff D.charts.cutoff_smooth A D.charts.hm.le han_pos
        U hU_open hU_covN D.charts_cutoff_standard hA_contN
      have hR_cut := earlySeedVRep_cutoff_continuousOn_of_local
        D.charts.cutoff D.charts.cutoff_smooth RicF D.charts.hm.le han_pos
        U hU_open hU_covN D.charts_cutoff_standard hR_contN
      have hu1_cont : ContinuousOn
          (fun s : ℝ => earlySeedToSobolevV D.tangent
            (earlySeedCutoffField (D.charts.cutoff s) (D.charts.cutoff_smooth s) (A s))) IccN :=
        earlySeedToSobolevV_continuousOn_of_joint_continuous D.tangent
          (fun s => earlySeedCutoffField (D.charts.cutoff s) (D.charts.cutoff_smooth s) (A s))
          (fun s hs => isSymmetricCylField_smulByFun _ _ (hA_symm s (hsub_Icc hs)))
          (fun s _ => isQuotientInvariantCylField_smulByFun _ _ (hχ_inv s) (hA_inv s))
          hA_cut.2 (hA_cut.1.mono fun _ hp => ⟨hp.1, trivial⟩)
      have hu2_cont : ContinuousOn
          (fun s : ℝ => earlySeedToSobolevV D.tangent (earlySeedRicciField
            (scaledChartMetric (D.charts.chart s) (S.base.metric (T - Real.exp (-s))) s)
            (D.charts.cutoff s) (D.charts.cutoff_smooth s))) IccN :=
        earlySeedToSobolevV_continuousOn_of_joint_continuous D.tangent
          (fun s => earlySeedRicciField
            (scaledChartMetric (D.charts.chart s) (S.base.metric (T - Real.exp (-s))) s)
            (D.charts.cutoff s) (D.charts.cutoff_smooth s))
          (fun s _ => isSymmetricCylField_smulByFun _ _ (hR_symm s))
          (fun s _ => isQuotientInvariantCylField_smulByFun _ _ (hχ_inv s) (hR_inv s))
          hR_cut.2 (hR_cut.1.mono fun _ hp => ⟨hp.1, trivial⟩)
      have hnum_cont : ContinuousOn
          (fun s : ℝ => earlySeedL2Inner (fun y => D.charts.cutoff s y • A s y) earlySeedE0) IccN :=
        earlySeedL2Inner_vRep_continuousOn
          (fun s => earlySeedCutoffField (D.charts.cutoff s) (D.charts.cutoff_smooth s) (A s))
          hA_cut.1 hA_cut.2
      have hden_cont : ContinuousOn
          (fun s : ℝ => earlySeedL2Inner
            (fun y => D.charts.cutoff s y • earlySeedRicciProfile
              (scaledChartMetric (D.charts.chart s) (S.base.metric (T - Real.exp (-s))) s) y)
            earlySeedE0) IccN :=
        earlySeedL2Inner_vRep_continuousOn
          (fun s => earlySeedRicciField
            (scaledChartMetric (D.charts.chart s) (S.base.metric (T - Real.exp (-s))) s)
            (D.charts.cutoff s) (D.charts.cutoff_smooth s))
          hR_cut.1 hR_cut.2
      have ha_meas : AEStronglyMeasurable
          (fun s : ℝ => earlySeedACoeff
            (scaledChartMetric (D.charts.chart s) (S.base.metric (T - Real.exp (-s))) s)
            (D.charts.cutoff s) (fun y => A s y))
          (volume.restrict IccN) :=
        ((hnum_cont.aestronglyMeasurable measurableSet_Icc).aemeasurable.div
          (hden_cont.aestronglyMeasurable measurableSet_Icc).aemeasurable).aestronglyMeasurable
      have hcomb : AEStronglyMeasurable
          (fun s : ℝ =>
            earlySeedToSobolevV D.tangent
                (earlySeedCutoffField (D.charts.cutoff s) (D.charts.cutoff_smooth s) (A s)) -
              earlySeedACoeff
                (scaledChartMetric (D.charts.chart s) (S.base.metric (T - Real.exp (-s))) s)
                (D.charts.cutoff s) (fun y => A s y) •
              earlySeedToSobolevV D.tangent (earlySeedRicciField
                (scaledChartMetric (D.charts.chart s) (S.base.metric (T - Real.exp (-s))) s)
                (D.charts.cutoff s) (D.charts.cutoff_smooth s)))
          (volume.restrict IccN) :=
        (hu1_cont.aestronglyMeasurable measurableSet_Icc).sub
          (ha_meas.smul (hu2_cont.aestronglyMeasurable measurableSet_Icc))
      refine hcomb.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact (hmem_and_eq s (hsub_Icc hs)).2.2.2.symm
    have hIoc_eq : Set.Ioc (j : ℝ) ((j : ℝ) + 1) =
        ⋃ n : ℕ, Set.Icc ((j : ℝ) + 1 / ((n : ℝ) + 2)) ((j : ℝ) + 1) := by
      ext s
      simp only [Set.mem_Ioc, Set.mem_iUnion, Set.mem_Icc]
      constructor
      · intro ⟨hlt, hle⟩
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
        refine ⟨n, ?_, hle⟩
        have h1 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        linarith
      · rintro ⟨n, h1, h2⟩
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        exact ⟨by linarith, h2⟩
    have hvol_eq : volume.restrict (Set.Icc (j : ℝ) ((j : ℝ) + 1)) =
        volume.restrict (Set.Ioc (j : ℝ) ((j : ℝ) + 1)) :=
      Measure.restrict_congr_set Ioc_ae_eq_Icc.symm
    rw [hvol_eq, hIoc_eq]
    exact (aestronglyMeasurable_iUnion_iff).mpr hmeas_Icc_sub
  · intro s hs
    obtain ⟨hS_v, hI_v, hM_v, _⟩ := hmem_and_eq s hs
    exact earlySeedToSobolevV_enorm_sq D.tangent _ hS_v hI_v hM_v

/-- **Genuine `L²([j, j+1]; V)` membership and Bochner norm bound in the true quotient Sobolev
Hilbert space `V = EarlySeedSobolevV D.tangent` (`paper/generic-type-i.tex:13184, 13320`)**,
proved **WITHOUT any auxiliary `hGeom` hypothesis** directly from `hS : IsSolutionOn (I := I3) S`,
`D : ProperEarlySeedData`, and `W : LinRicDeTurckSolution`:
1. `MemLp u 2 (volume.restrict [j, j+1])` for `u : ℝ → EarlySeedSobolevV D.tangent`;
2. `eLpNorm u 2 (volume.restrict [j, j+1]) ≤ C e^{λ j} ‖v‖_{C⁰}`;
3. `IntegrableOn (fun s => ‖u s‖ ^ 2) [j, j+1]` and the literal Bochner `L²([j, j+1]; V)` norm
   bound `√(∫_{[j, j+1]} ‖v_s(K_h)‖_V² ds) ≤ C e^{λ j} ‖v‖_{C⁰}`. -/
theorem ProperEarlySeedData.unit_interval_sobolev_memLp_and_l2_bound
    {S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    (hS : IsSolutionOn (I := I3) S)
    {K : M → ℝ → M → ℝ → ℝ} {z : TerminalKernel (S := S) (K := K)}
    (D : ProperEarlySeedData (M := M) (S := S) K z)
    {j : ℤ} (hj_pos : 0 < (j : ℝ)) (hj : D.onset ≤ (j : ℝ))
    {v : InitialTensor M} (hv : c0NormAt D.g0 v < ⊤)
    (W : LinRicDeTurckSolution (S := S) v) :
    let u := earlySeedSobolevTrajectory (S := S) D.tangent D.charts W
    let μJ := volume.restrict (Set.Icc (j : ℝ) ((j : ℝ) + 1))
    let B := ENNReal.ofReal (D.unitConstant * Real.exp (earlyLambda D.tangent * (j : ℝ))) *
      c0NormAt D.g0 v
    MemLp u 2 μJ ∧
    eLpNorm u 2 μJ ≤ B ∧
    IntegrableOn (fun s => ‖u s‖ ^ 2) (Set.Icc (j : ℝ) ((j : ℝ) + 1)) ∧
    ENNReal.ofReal (Real.sqrt (∫ s in Set.Icc (j : ℝ) ((j : ℝ) + 1), ‖u s‖ ^ 2)) ≤ B := by
  intro u μJ B
  obtain ⟨hmeas, henorm⟩ := earlySeedSobolevTrajectory_aestronglyMeasurable hS D hj_pos hj W
  have hlint_eq : ∫⁻ s in Set.Icc (j : ℝ) ((j : ℝ) + 1), ‖u s‖ₑ ^ 2 =
      earlySeedUnitIntervalEnergySq (S := S) D.charts W j :=
    setLIntegral_congr_fun measurableSet_Icc fun s hs => henorm s hs
  have hsq_le : ∫⁻ s in Set.Icc (j : ℝ) ((j : ℝ) + 1), ‖u s‖ₑ ^ 2 ≤ B ^ 2 := by
    rw [hlint_eq]
    exact D.unit_interval_uniform j hj W
  have hB_lt : B < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hv
  have help_eq : eLpNorm u 2 μJ =
      (∫⁻ s in Set.Icc (j : ℝ) ((j : ℝ) + 1), ‖u s‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hmeas]
    simp only [ENNReal.toReal_ofNat, eLpNorm'_eq_lintegral_enorm, one_div]
    congr 1
    refine lintegral_congr fun s => ?_
    rw [ENNReal.rpow_two]
  have help_le : eLpNorm u 2 μJ ≤ B := by
    rw [help_eq]
    calc
      (∫⁻ s in Set.Icc (j : ℝ) ((j : ℝ) + 1), ‖u s‖ₑ ^ 2) ^ (1 / 2 : ℝ)
          ≤ (B ^ 2) ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow hsq_le (by norm_num)
      _ = B := by
          rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
          norm_num
  have hmemLp : MemLp u 2 μJ := lt_of_le_of_lt help_le hB_lt
  have hint : IntegrableOn (fun s => ‖u s‖ ^ 2) (Set.Icc (j : ℝ) ((j : ℝ) + 1)) :=
    hmemLp.integrable_norm_pow (by norm_num)
  have hboch :
      ENNReal.ofReal (Real.sqrt (∫ s in Set.Icc (j : ℝ) ((j : ℝ) + 1), ‖u s‖ ^ 2)) ≤ B := by
    have hnn : ∀ s : ℝ, 0 ≤ ‖u s‖ ^ 2 := fun s => sq_nonneg _
    have hofReal :
        ENNReal.ofReal (∫ s in Set.Icc (j : ℝ) ((j : ℝ) + 1), ‖u s‖ ^ 2) =
          ∫⁻ s in Set.Icc (j : ℝ) ((j : ℝ) + 1), ‖u s‖ₑ ^ 2 := by
      rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn)]
      refine lintegral_congr fun s => ?_
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    have hsqrt :
        ENNReal.ofReal (Real.sqrt (∫ s in Set.Icc (j : ℝ) ((j : ℝ) + 1), ‖u s‖ ^ 2)) =
          (ENNReal.ofReal (∫ s in Set.Icc (j : ℝ) ((j : ℝ) + 1), ‖u s‖ ^ 2)) ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg hnn) (by norm_num)]
    rw [hsqrt, hofReal, ← help_eq]
    exact help_le
  exact ⟨hmemLp, help_le, hint, hboch⟩

/-- The Section 13 model Hermite profile `H_q(x)` of `paper/generic-type-i.tex:14148`:
`H_1(x) = x` on a signed axis (`.product` / `.untwisted`) and `H_2(x) = x² - 2` on a
reflected axis (`.reflected`), matching `e_1 = x g_S`, `e_2 = (x² - 2) g_S`, and
`DR_ḡ(e_i) = -H_i - 2 H_i''`. -/
def earlySeedHermiteProfile (q : Sec10CylinderQuotient) (x : ℝ) : ℝ :=
  match q with
  | .reflected => x ^ 2 - 2
  | _ => x

/-- The constant second derivative `H_q''` of `earlySeedHermiteProfile q` (`0` for `H_1 = x`,
`2` for `H_2 = x² - 2`; `paper/generic-type-i.tex:14148`). -/
def scalarProfileSecondDeriv (q : Sec10CylinderQuotient) : ℝ :=
  match q with
  | .reflected => 2
  | _ => 0

/-- The admissibility of the two scalar tests `ρ`, `ψ` of `paper:14301--14305` and
`paper:14148--14156`: smooth, compactly supported in the axial direction, invariant
under the quotient action, `ρ ≥ 0` with `∫ρ dμ = 1`, `ψ` of Gaussian mean zero, and the
normalized shape test `∫ ψ (-H_q - 2H_q'') dμ = 1` with `H_1(x) = x` and `H_2(x) = x² - 2`.
The last condition is the manuscript's normalization of `ψ_i`; it excludes the zero test,
which has response `0`. -/
def IsScalarTestPair (q : Sec10CylinderQuotient) (ρ ψ : Sec10Cyl → ℝ) : Prop :=
  ContMDiff Sec10CylModel 𝓘(ℝ, ℝ) ∞ ρ ∧
    ContMDiff Sec10CylModel 𝓘(ℝ, ℝ) ∞ ψ ∧
    (∀ y, 0 ≤ ρ y) ∧
    (∀ y, ρ ((Sec10CylinderQuotient.act q) y) = ρ y) ∧
    (∀ y, ψ ((Sec10CylinderQuotient.act q) y) = ψ y) ∧
    (∃ R : ℝ, 0 ≤ R ∧ ∀ y, ρ y ≠ 0 → |y.2| ≤ R) ∧
    (∃ R : ℝ, 0 ≤ R ∧ ∀ y, ψ y ≠ 0 → |y.2| ≤ R) ∧
    (∫ y, ρ y ∂cylinderGaussianMeasure = 1) ∧
    (∫ y, ψ y ∂cylinderGaussianMeasure = 0) ∧
    (∫ y, ψ y * (-(earlySeedHermiteProfile q y.2) - 2 * scalarProfileSecondDeriv q)
        ∂cylinderGaussianMeasure = 1)

/-- Admissibility of the even axial scalar weight `ρ` of `cor:initial-synchronous-observations`
(`paper/generic-type-i.tex:14307--14309`): smooth, axial, even in `x`, nonnegative,
compactly supported in the axial direction, with Gaussian mass `∫ ρ dμ = 1`. -/
def IsEvenAxialWeight (ρ : Sec10Cyl → ℝ) : Prop :=
  ContMDiff Sec10CylModel 𝓘(ℝ, ℝ) ∞ ρ ∧
    (∀ y z : Sec10Cyl, y.2 = z.2 → ρ y = ρ z) ∧
    (∀ y : Sec10Cyl, ρ (y.1, -y.2) = ρ y) ∧
    (∀ y : Sec10Cyl, 0 ≤ ρ y) ∧
    (∃ R : ℝ, 0 ≤ R ∧ ∀ y : Sec10Cyl, ρ y ≠ 0 → |y.2| ≤ R) ∧
    (∫ y, ρ y ∂cylinderGaussianMeasure = 1)

/-- The Gaussian mean `H̄_q(φ) = (∫ φ H_q dμ) / (∫ φ dμ)` of `paper:14151`. -/
noncomputable def earlySeedMean (q : Sec10CylinderQuotient) (φ : Sec10Cyl → ℝ) : ℝ :=
  (∫ z, φ z * earlySeedHermiteProfile q z.2 ∂cylinderGaussianMeasure) /
    (∫ z, φ z ∂cylinderGaussianMeasure)

/-- The Gaussian variance `∫ φ (H_q - H̄_q(φ))² dμ` of `paper:14153`. -/
noncomputable def earlySeedVariance (q : Sec10CylinderQuotient) (φ : Sec10Cyl → ℝ) : ℝ :=
  ∫ z, φ z * (earlySeedHermiteProfile q z.2 - earlySeedMean q φ) ^ 2 ∂cylinderGaussianMeasure

/-- The normalized shape test `ψ_i` of `paper:14152`, built literally from a smooth,
compactly supported, even axial profile `φ`.  For `φ = earlySeedStdRho`, positive variance,
parity, mean zero, and response `+1` are proved below (`earlySeedStdPair_isScalarTestPair`). -/
noncomputable def earlySeedNormalizedPsi (q : Sec10CylinderQuotient)
    (φ : Sec10Cyl → ℝ) (y : Sec10Cyl) : ℝ :=
  -(φ y * (earlySeedHermiteProfile q y.2 - earlySeedMean q φ)) / earlySeedVariance q φ

/-! ### Concrete scalar tests constructed from the even axial bump (`paper:14148--14159`) -/

section ConcreteScalarTests

attribute [local instance] sphereMeasurableSpace sphereBorelSpace

/-- The smooth, even, nonnegative, compactly supported axial bump
`φ(ω, x) = smoothTransition (1 - x²)` (`paper/generic-type-i.tex:14148`), supported in
`(-1, 1)` and strictly positive on `(-1, 1)`. -/
def earlySeedEvenBump (y : Sec10Cyl) : ℝ :=
  Real.smoothTransition (1 - y.2 ^ 2)

theorem earlySeedEvenBump_smooth : ContMDiff Sec10CylModel 𝓘(ℝ, ℝ) ∞ earlySeedEvenBump := by
  have h1 : ContDiff ℝ ∞ (fun x : ℝ => Real.smoothTransition (1 - x ^ 2)) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))
  have heq : earlySeedEvenBump = (fun x : ℝ => Real.smoothTransition (1 - x ^ 2)) ∘ Prod.snd := rfl
  rw [heq]
  exact h1.comp_contMDiff contMDiff_snd

theorem earlySeedEvenBump_nonneg (y : Sec10Cyl) : 0 ≤ earlySeedEvenBump y :=
  Real.smoothTransition.nonneg _

theorem earlySeedEvenBump_ne_zero_iff (y : Sec10Cyl) :
    earlySeedEvenBump y ≠ 0 ↔ |y.2| < 1 := by
  have h1 : earlySeedEvenBump y ≠ 0 ↔ 0 < 1 - y.2 ^ 2 := by
    unfold earlySeedEvenBump
    constructor
    · intro h
      by_contra hle
      exact h (Real.smoothTransition.zero_of_nonpos (not_lt.1 hle))
    · intro h hzero
      exact (ne_of_gt (Real.smoothTransition.pos_of_pos h)) hzero
  rw [h1, abs_lt]
  constructor
  · intro h; constructor <;> nlinarith
  · intro h; nlinarith [h.1, h.2]

private lemma sec13_isCompact_tube (R : ℝ) : IsCompact (tube R) := by
  have hclosed : IsClosed (tube R) := by
    have h : IsClosed {y : Sec10Cyl | y.2 ∈ Set.Icc (-R) R} :=
      isClosed_Icc.preimage continuous_snd
    simpa only [tube, abs_le, Set.mem_Icc] using h
  have hsub : tube R ⊆ (Set.univ : Set SpatialNeckSphere) ×ˢ Set.Icc (-R) R := by
    intro y hy
    exact ⟨Set.mem_univ _, abs_le.mp hy⟩
  exact (isCompact_univ.prod isCompact_Icc).of_isClosed_subset hclosed hsub

private instance sec13_sphereAreaMeasure_isOpenPos : sphereAreaMeasure.IsOpenPosMeasure := by
  have : (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
      (I := 𝓡 2) (M := CylinderSphere) sphereMetric).IsOpenPosMeasure :=
    DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure_isOpenPosMeasure
      (I := 𝓡 2) (M := CylinderSphere) sphereMetric
  exact MeasureTheory.Measure.isOpenPosMeasure_smul
    (μ := DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
      (I := 𝓡 2) (M := CylinderSphere) sphereMetric)
    (c := (ENNReal.ofReal (8 * Real.pi))⁻¹) (by
      simp only [ne_eq, ENNReal.inv_eq_zero]
      exact ENNReal.ofReal_ne_top)

private instance sec13_gaussianReal_two_isOpenPos :
    (ProbabilityTheory.gaussianReal 0 2).IsOpenPosMeasure :=
  (ProbabilityTheory.gaussianReal_absolutelyContinuous' 0 (v := 2) (by norm_num)).isOpenPosMeasure

private instance sec13_cylinderGaussianMeasure_isOpenPos :
    cylinderGaussianMeasure.IsOpenPosMeasure := by
  rw [cylinderGaussianMeasure]
  infer_instance

private instance sec13_cylinderGaussianMeasure_isFiniteOnCompacts :
    IsFiniteMeasureOnCompacts cylinderGaussianMeasure where
  lt_top_of_isCompact _K _hK := by
    calc cylinderGaussianMeasure _K ≤ cylinderGaussianMeasure Set.univ :=
          measure_mono (Set.subset_univ _)
      _ < (∞ : ℝ≥0∞) := by
          rw [cylinderGaussianMeasure_univ]
          exact ENNReal.one_lt_top

private lemma sec13_integrable_of_tube_support {f : Sec10Cyl → ℝ} (hf : Continuous f)
    (hsupp : ∀ y : Sec10Cyl, f y ≠ 0 → |y.2| ≤ 1) :
    Integrable f cylinderGaussianMeasure :=
  hf.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (sec13_isCompact_tube 1) fun y hy =>
      hsupp y hy)

theorem earlySeedEvenBump_integrable :
    Integrable earlySeedEvenBump cylinderGaussianMeasure :=
  sec13_integrable_of_tube_support earlySeedEvenBump_smooth.continuous fun y hy =>
    (earlySeedEvenBump_ne_zero_iff y |>.1 hy).le

theorem integral_earlySeedEvenBump_pos :
    0 < ∫ y, earlySeedEvenBump y ∂cylinderGaussianMeasure := by
  rw [integral_pos_iff_support_of_nonneg earlySeedEvenBump_nonneg earlySeedEvenBump_integrable]
  have hsupp : Function.support earlySeedEvenBump = {y : Sec10Cyl | |y.2| < 1} := by
    ext y; exact earlySeedEvenBump_ne_zero_iff y
  rw [hsupp]
  have hopen : IsOpen {y : Sec10Cyl | |y.2| < 1} :=
    isOpen_lt continuous_snd.abs continuous_const
  refine hopen.measure_pos cylinderGaussianMeasure
    ⟨(⟨EuclideanSpace.single 0 1, by simp⟩, (0 : ℝ)), ?_⟩
  simp

/-- The concrete even axial weight `ρ` of `paper/generic-type-i.tex:14148, 14308`:
the Gaussian-normalized smooth even bump supported in `|x| ≤ 1`. -/
noncomputable def earlySeedStdRho (y : Sec10Cyl) : ℝ :=
  (∫ z, earlySeedEvenBump z ∂cylinderGaussianMeasure)⁻¹ * earlySeedEvenBump y

theorem earlySeedStdRho_smooth : ContMDiff Sec10CylModel 𝓘(ℝ, ℝ) ∞ earlySeedStdRho :=
  contMDiff_const.mul earlySeedEvenBump_smooth

theorem earlySeedStdRho_nonneg (y : Sec10Cyl) : 0 ≤ earlySeedStdRho y :=
  mul_nonneg (inv_pos.mpr integral_earlySeedEvenBump_pos).le (earlySeedEvenBump_nonneg y)

theorem earlySeedStdRho_axial (y z : Sec10Cyl) (h : y.2 = z.2) :
    earlySeedStdRho y = earlySeedStdRho z := by
  simp [earlySeedStdRho, earlySeedEvenBump, h]

theorem earlySeedStdRho_even (y : Sec10Cyl) :
    earlySeedStdRho (y.1, -y.2) = earlySeedStdRho y := by
  simp [earlySeedStdRho, earlySeedEvenBump]

theorem earlySeedStdRho_support (y : Sec10Cyl) (hy : earlySeedStdRho y ≠ 0) : |y.2| ≤ 1 := by
  have hb : earlySeedEvenBump y ≠ 0 := fun h0 => hy (by simp [earlySeedStdRho, h0])
  exact ((earlySeedEvenBump_ne_zero_iff y).1 hb).le

theorem earlySeedStdRho_integral :
    ∫ y, earlySeedStdRho y ∂cylinderGaussianMeasure = 1 := by
  unfold earlySeedStdRho
  rw [integral_const_mul]
  exact inv_mul_cancel₀ (ne_of_gt integral_earlySeedEvenBump_pos)

theorem earlySeedStdRho_isEvenAxialWeight : IsEvenAxialWeight earlySeedStdRho :=
  ⟨earlySeedStdRho_smooth, earlySeedStdRho_axial, earlySeedStdRho_even,
   earlySeedStdRho_nonneg, ⟨1, by norm_num, earlySeedStdRho_support⟩, earlySeedStdRho_integral⟩

private lemma sec13_hermiteProfile_contMDiff (q : Sec10CylinderQuotient) :
    ContMDiff Sec10CylModel 𝓘(ℝ, ℝ) ∞ (fun y : Sec10Cyl => earlySeedHermiteProfile q y.2) := by
  cases q with
  | reflected =>
    change ContMDiff Sec10CylModel 𝓘(ℝ, ℝ) ∞ (fun y : Sec10Cyl => y.2 ^ 2 - 2)
    exact (contMDiff_snd.pow 2).sub contMDiff_const
  | product =>
    change ContMDiff Sec10CylModel 𝓘(ℝ, ℝ) ∞ (fun y : Sec10Cyl => y.2)
    exact contMDiff_snd
  | untwisted =>
    change ContMDiff Sec10CylModel 𝓘(ℝ, ℝ) ∞ (fun y : Sec10Cyl => y.2)
    exact contMDiff_snd

private def sec13AxialNegEquiv : Sec10Cyl ≃ᵐ Sec10Cyl :=
  (MeasurableEquiv.refl SpatialNeckSphere).prodCongr (MeasurableEquiv.neg ℝ)

private lemma sec13_axialNeg_measurePreserving :
    MeasurePreserving sec13AxialNegEquiv
      cylinderGaussianMeasure cylinderGaussianMeasure := by
  have : IsProbabilityMeasure sphereAreaMeasure := ⟨sphereAreaMeasure_univ⟩
  have hneg : MeasurePreserving (MeasurableEquiv.neg ℝ)
      (ProbabilityTheory.gaussianReal 0 2) (ProbabilityTheory.gaussianReal 0 2) := by
    refine ⟨(MeasurableEquiv.neg ℝ).measurable, ?_⟩
    simpa [MeasurableEquiv.neg] using
      (ProbabilityTheory.gaussianReal_map_neg (μ := (0 : ℝ)) (v := (2 : NNReal)))
  have hprod := (MeasurePreserving.id sphereAreaMeasure).prod hneg
  simpa [sec13AxialNegEquiv, cylinderGaussianMeasure, MeasurableEquiv.prodCongr, Prod.map]
    using hprod

/-- For `q ≠ .reflected` (`H_q(x) = x`), the Gaussian mean of `H_q` against the even bump
`earlySeedStdRho` vanishes identically by `x ↦ -x` symmetry of `cylinderGaussianMeasure`. -/
theorem earlySeedMean_stdRho_zero_of_ne_reflected (q : Sec10CylinderQuotient)
    (hq : q ≠ .reflected) :
    earlySeedMean q earlySeedStdRho = 0 := by
  have hprof : ∀ x : ℝ, earlySeedHermiteProfile q x = x := by
    cases q <;> simp [earlySeedHermiteProfile] at hq ⊢
  have hint : ∫ y, earlySeedStdRho y * y.2 ∂cylinderGaussianMeasure = 0 := by
    have hmp := sec13_axialNeg_measurePreserving
    have hchange :
        ∫ y, earlySeedStdRho y * y.2 ∂cylinderGaussianMeasure =
          ∫ y, earlySeedStdRho (y.1, -y.2) * (-y.2) ∂cylinderGaussianMeasure := by
      have h := hmp.integral_comp' (g := fun y : Sec10Cyl => earlySeedStdRho y * y.2)
      have heq : ∀ y : Sec10Cyl, sec13AxialNegEquiv y = (y.1, -y.2) := fun _ => rfl
      simp_rw [heq] at h
      exact h.symm
    have hneg : (∫ y, earlySeedStdRho (y.1, -y.2) * (-y.2) ∂cylinderGaussianMeasure) =
        -(∫ y, earlySeedStdRho y * y.2 ∂cylinderGaussianMeasure) := by
      have hrew : (fun y : Sec10Cyl => earlySeedStdRho (y.1, -y.2) * (-y.2)) =
          fun y : Sec10Cyl => -(earlySeedStdRho y * y.2) := by
        funext y
        rw [earlySeedStdRho_even y]
        ring
      rw [hrew, integral_neg]
    linarith
  unfold earlySeedMean
  simp_rw [hprof]
  rw [hint, zero_div]

/-- Positive variance of `earlySeedHermiteProfile q` against `earlySeedStdRho` for every
quotient `q` (`paper/generic-type-i.tex:14155`). -/
theorem earlySeedVariance_stdRho_pos (q : Sec10CylinderQuotient) :
    0 < earlySeedVariance q earlySeedStdRho := by
  set m : ℝ := earlySeedMean q earlySeedStdRho
  let f : Sec10Cyl → ℝ := fun y => earlySeedStdRho y * (earlySeedHermiteProfile q y.2 - m) ^ 2
  have hf_cont : Continuous f :=
    earlySeedStdRho_smooth.continuous.mul
      (((sec13_hermiteProfile_contMDiff q).continuous.sub continuous_const).pow 2)
  have hf_nn : ∀ y, 0 ≤ f y := fun y => mul_nonneg (earlySeedStdRho_nonneg y) (sq_nonneg _)
  have hf_int : Integrable f cylinderGaussianMeasure :=
    sec13_integrable_of_tube_support hf_cont fun y hy =>
      earlySeedStdRho_support y fun h0 => hy (by simp [f, h0])
  let ω0 : SpatialNeckSphere := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hwitness : ∃ x : ℝ, |x| < 1 ∧ earlySeedHermiteProfile q x ≠ m := by
    cases q with
    | reflected =>
      by_cases hm : (0 : ℝ) ^ 2 - 2 = m
      · refine ⟨1 / 2, by norm_num, ?_⟩
        simp [earlySeedHermiteProfile]
        linarith
      · exact ⟨0, by norm_num, by simpa [earlySeedHermiteProfile] using hm⟩
    | product =>
      by_cases hm : (0 : ℝ) = m
      · refine ⟨1 / 2, by norm_num, ?_⟩
        simp [earlySeedHermiteProfile]; linarith
      · exact ⟨0, by norm_num, by simpa [earlySeedHermiteProfile] using hm⟩
    | untwisted =>
      by_cases hm : (0 : ℝ) = m
      · refine ⟨1 / 2, by norm_num, ?_⟩
        simp [earlySeedHermiteProfile]; linarith
      · exact ⟨0, by norm_num, by simpa [earlySeedHermiteProfile] using hm⟩
  obtain ⟨x0, hx0_lt, hx0_ne⟩ := hwitness
  have hfp0 : 0 < f (ω0, x0) := by
    have hbpos : 0 < earlySeedEvenBump (ω0, x0) := by
      have hne : earlySeedEvenBump (ω0, x0) ≠ 0 := (earlySeedEvenBump_ne_zero_iff (ω0, x0)).2 hx0_lt
      exact lt_of_le_of_ne (earlySeedEvenBump_nonneg _) (Ne.symm hne)
    have hrpos : 0 < earlySeedStdRho (ω0, x0) :=
      mul_pos (inv_pos.mpr integral_earlySeedEvenBump_pos) hbpos
    exact mul_pos hrpos (sq_pos_of_ne_zero (sub_ne_zero.2 hx0_ne))
  have hopen : IsOpen {y : Sec10Cyl | 0 < f y} := isOpen_lt continuous_const hf_cont
  have hposV : 0 < cylinderGaussianMeasure {y : Sec10Cyl | 0 < f y} :=
    hopen.measure_pos cylinderGaussianMeasure ⟨(ω0, x0), hfp0⟩
  have hsupp_pos : 0 < cylinderGaussianMeasure (Function.support f) :=
    lt_of_lt_of_le hposV (measure_mono fun _ hy => ne_of_gt hy)
  exact (integral_pos_iff_support_of_nonneg hf_nn hf_int).2 hsupp_pos

/-- The canonical fixed normalized shape test `ψ_q` of `prop:proper-early-seed` and
`cor:initial-synchronous-observations` (`paper/generic-type-i.tex:14148--14159`),
explicitly constructed from the smooth even axial bump `earlySeedStdRho`. -/
noncomputable def earlySeedStdPsi (q : Sec10CylinderQuotient) : Sec10Cyl → ℝ :=
  earlySeedNormalizedPsi q earlySeedStdRho

theorem earlySeedStdPsi_smooth (q : Sec10CylinderQuotient) :
    ContMDiff Sec10CylModel 𝓘(ℝ, ℝ) ∞ (earlySeedStdPsi q) := by
  unfold earlySeedStdPsi earlySeedNormalizedPsi
  exact ((earlySeedStdRho_smooth.mul
    ((sec13_hermiteProfile_contMDiff q).sub contMDiff_const)).neg).div_const _

theorem earlySeedStdPsi_support (q : Sec10CylinderQuotient) (y : Sec10Cyl)
    (hy : earlySeedStdPsi q y ≠ 0) : |y.2| ≤ 1 := by
  apply earlySeedStdRho_support y
  intro h0
  apply hy
  simp [earlySeedStdPsi, earlySeedNormalizedPsi, h0]

/-- Exact odd axial parity of `earlySeedStdPsi q` on `.product` and `.untwisted`
(`paper/generic-type-i.tex:14158`). -/
theorem earlySeedStdPsi_odd_of_ne_reflected (q : Sec10CylinderQuotient)
    (hq : q ≠ .reflected) (y : Sec10Cyl) :
    earlySeedStdPsi q (y.1, -y.2) = -earlySeedStdPsi q y := by
  have hm : earlySeedMean q earlySeedStdRho = 0 :=
    earlySeedMean_stdRho_zero_of_ne_reflected q hq
  have hprof : ∀ x : ℝ, earlySeedHermiteProfile q x = x := by
    cases q <;> simp [earlySeedHermiteProfile] at hq ⊢
  unfold earlySeedStdPsi earlySeedNormalizedPsi
  rw [hm, earlySeedStdRho_even y, hprof (-y.2), hprof y.2]
  ring

/-- Exact even axial parity of `earlySeedStdPsi .reflected` (`paper/generic-type-i.tex:14158`). -/
theorem earlySeedStdPsi_even_reflected (y : Sec10Cyl) :
    earlySeedStdPsi .reflected (y.1, -y.2) = earlySeedStdPsi .reflected y := by
  unfold earlySeedStdPsi earlySeedNormalizedPsi
  rw [earlySeedStdRho_even y]
  simp [earlySeedHermiteProfile]

/-- Quotient invariance of `earlySeedStdPsi q` for every quotient `q` (`paper:14158--14159`). -/
theorem earlySeedStdPsi_quotient_invariant (q : Sec10CylinderQuotient) (y : Sec10Cyl) :
    earlySeedStdPsi q (q.act y) = earlySeedStdPsi q y := by
  cases q with
  | product => rfl
  | untwisted =>
    unfold earlySeedStdPsi earlySeedNormalizedPsi
    have hr : earlySeedStdRho (-y.1, y.2) = earlySeedStdRho y :=
      earlySeedStdRho_axial (-y.1, y.2) y rfl
    simp [Sec10CylinderQuotient.act, hr]
  | reflected =>
    unfold earlySeedStdPsi earlySeedNormalizedPsi
    have hr : earlySeedStdRho (-y.1, -y.2) = earlySeedStdRho y := by
      rw [earlySeedStdRho_axial (-y.1, -y.2) (y.1, -y.2) rfl, earlySeedStdRho_even y]
    simp [Sec10CylinderQuotient.act, earlySeedHermiteProfile, hr]

/-- Mean-zero normalization `∫ ψ_q dμ = 0` (`paper/generic-type-i.tex:14156`). -/
theorem earlySeedStdPsi_integral_zero (q : Sec10CylinderQuotient) :
    ∫ y, earlySeedStdPsi q y ∂cylinderGaussianMeasure = 0 := by
  set m := earlySeedMean q earlySeedStdRho
  set v := earlySeedVariance q earlySeedStdRho
  have h1 : Integrable (fun y : Sec10Cyl => earlySeedStdRho y * earlySeedHermiteProfile q y.2)
      cylinderGaussianMeasure :=
    sec13_integrable_of_tube_support
      (earlySeedStdRho_smooth.continuous.mul (sec13_hermiteProfile_contMDiff q).continuous)
      fun y hy => earlySeedStdRho_support y fun h0 => hy (by simp [h0])
  have h2 : Integrable (fun y : Sec10Cyl => m * earlySeedStdRho y) cylinderGaussianMeasure :=
    (sec13_integrable_of_tube_support earlySeedStdRho_smooth.continuous
      earlySeedStdRho_support).const_mul m
  have hnum : ∫ y, earlySeedStdRho y * (earlySeedHermiteProfile q y.2 - m)
      ∂cylinderGaussianMeasure = 0 := by
    have hrew : (fun y : Sec10Cyl => earlySeedStdRho y * (earlySeedHermiteProfile q y.2 - m)) =
        fun y => earlySeedStdRho y * earlySeedHermiteProfile q y.2 - m * earlySeedStdRho y := by
      funext y; ring
    rw [hrew, integral_sub h1 h2, integral_const_mul, earlySeedStdRho_integral]
    have hm_eq : m = ∫ y, earlySeedStdRho y * earlySeedHermiteProfile q y.2
        ∂cylinderGaussianMeasure := by
      simp [m, earlySeedMean, earlySeedStdRho_integral]
    linarith
  have hrew : earlySeedStdPsi q =
      fun y => (-v⁻¹) * (earlySeedStdRho y * (earlySeedHermiteProfile q y.2 - m)) := by
    funext y
    unfold earlySeedStdPsi earlySeedNormalizedPsi
    change -(earlySeedStdRho y * (earlySeedHermiteProfile q y.2 - m)) / v = _
    ring
  rw [hrew, integral_const_mul, hnum, mul_zero]

/-- Shape response normalization `∫ ψ_q (-H_q - 2 H_q'') dμ = 1`
(`paper/generic-type-i.tex:14156`). -/
theorem earlySeedStdPsi_response_eq_one (q : Sec10CylinderQuotient) :
    ∫ y, earlySeedStdPsi q y * (-(earlySeedHermiteProfile q y.2) - 2 * scalarProfileSecondDeriv q)
      ∂cylinderGaussianMeasure = 1 := by
  set m := earlySeedMean q earlySeedStdRho
  set v := earlySeedVariance q earlySeedStdRho
  have hv_ne : v ≠ 0 := ne_of_gt (earlySeedVariance_stdRho_pos q)
  have hsq_int : Integrable (fun y : Sec10Cyl =>
      earlySeedStdRho y * (earlySeedHermiteProfile q y.2 - m) ^ 2) cylinderGaussianMeasure :=
    sec13_integrable_of_tube_support
      (earlySeedStdRho_smooth.continuous.mul
        (((sec13_hermiteProfile_contMDiff q).continuous.sub continuous_const).pow 2))
      fun y hy => earlySeedStdRho_support y fun h0 => hy (by simp [h0])
  have hlin_int : Integrable (fun y : Sec10Cyl =>
      earlySeedStdRho y * (earlySeedHermiteProfile q y.2 - m)) cylinderGaussianMeasure :=
    sec13_integrable_of_tube_support
      (earlySeedStdRho_smooth.continuous.mul
        ((sec13_hermiteProfile_contMDiff q).continuous.sub continuous_const))
      fun y hy => earlySeedStdRho_support y fun h0 => hy (by simp [h0])
  have hlin_zero : ∫ y, earlySeedStdRho y * (earlySeedHermiteProfile q y.2 - m)
      ∂cylinderGaussianMeasure = 0 := by
    have h0 := earlySeedStdPsi_integral_zero q
    have hrew : earlySeedStdPsi q =
        fun y => (-v⁻¹) * (earlySeedStdRho y * (earlySeedHermiteProfile q y.2 - m)) := by
      funext y
      unfold earlySeedStdPsi earlySeedNormalizedPsi
      change -(earlySeedStdRho y * (earlySeedHermiteProfile q y.2 - m)) / v = _
      ring
    rw [hrew, integral_const_mul] at h0
    have hneg_ne : -v⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hv_ne)
    exact (mul_eq_zero.mp h0).resolve_left hneg_ne
  have hrew : (fun y : Sec10Cyl =>
        earlySeedStdPsi q y *
          (-(earlySeedHermiteProfile q y.2) - 2 * scalarProfileSecondDeriv q)) =
      fun y => v⁻¹ * (earlySeedStdRho y * (earlySeedHermiteProfile q y.2 - m) ^ 2 +
        (m + 2 * scalarProfileSecondDeriv q) *
          (earlySeedStdRho y * (earlySeedHermiteProfile q y.2 - m))) := by
    funext y
    unfold earlySeedStdPsi earlySeedNormalizedPsi
    change (-(earlySeedStdRho y * (earlySeedHermiteProfile q y.2 - m)) / v) *
      (-(earlySeedHermiteProfile q y.2) - 2 * scalarProfileSecondDeriv q) = _
    ring
  rw [hrew, integral_const_mul,
    integral_add hsq_int (hlin_int.const_mul (m + 2 * scalarProfileSecondDeriv q)),
    integral_const_mul, hlin_zero, mul_zero, add_zero]
  exact inv_mul_cancel₀ hv_ne

/-- Any even axial weight `ρ` (`paper:14308`) paired with the constructed normalized test
`earlySeedStdPsi q` (`paper:14148--14159`) forms an admissible `IsScalarTestPair q`. -/
theorem isScalarTestPair_of_isEvenAxialWeight (q : Sec10CylinderQuotient) {ρ : Sec10Cyl → ℝ}
    (hρ : IsEvenAxialWeight ρ) :
    IsScalarTestPair q ρ (earlySeedStdPsi q) := by
  obtain ⟨hρ_sm, hρ_ax, hρ_ev, hρ_nn, hρ_supp, hρ_mass⟩ := hρ
  refine ⟨hρ_sm, earlySeedStdPsi_smooth q, hρ_nn, ?_, earlySeedStdPsi_quotient_invariant q,
    hρ_supp, ⟨1, by norm_num, earlySeedStdPsi_support q⟩, hρ_mass,
    earlySeedStdPsi_integral_zero q, earlySeedStdPsi_response_eq_one q⟩
  intro y
  cases q with
  | product => rfl
  | untwisted => exact hρ_ax (-y.1, y.2) y rfl
  | reflected =>
    rw [show Sec10CylinderQuotient.act .reflected y = (-y.1, -y.2) from rfl]
    rw [hρ_ax (-y.1, -y.2) (y.1, -y.2) rfl, hρ_ev y]

/-- The concrete pair `(earlySeedStdRho, earlySeedStdPsi q)` built from the even axial bump
of `paper:14148` inhabits `IsScalarTestPair q` for every quotient `q`. -/
theorem earlySeedStdPair_isScalarTestPair (q : Sec10CylinderQuotient) :
    IsScalarTestPair q earlySeedStdRho (earlySeedStdPsi q) :=
  isScalarTestPair_of_isEvenAxialWeight q earlySeedStdRho_isEvenAxialWeight

end ConcreteScalarTests

/-! ## Nonlinear two-flow comparison data -/

/-- The universal exponent threshold `E_min` of Bamler--Kleiner Theorem 1.5
(`GenericTypeI.Blackbox.bk_strong_stability`, `paper/generic-type-i.tex:13333`). -/
noncomputable def earlySeedBKThreshold : ℝ :=
  Classical.choose GenericTypeI.Blackbox.bk_strong_stability

/-- The shifted reference slice `Q_S(b) = e^S F_S^* g(T - (1+b)e^{-S})` of
`paper:13343`. -/
noncomputable def earlySeedShiftedMetric
    {S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ} {z : TerminalKernel (S := S) (K := K)}
    (D : ProperEarlySeedData (M := M) (S := S) K z) (s b : ℝ) :
    SmoothRiemannianMetric Sec10CylModel Sec10Cyl :=
  scaledChartMetric (D.charts.chart s)
    (S.base.metric (T - (1 + b) * Real.exp (-s))) s

/-- The pointwise tensor difference `G - Q` of two metrics. -/
noncomputable def earlySeedMetricDiff
    (G Q : SmoothRiemannianMetric Sec10CylModel Sec10Cyl) :
    (y : Sec10Cyl) → Tensor02At (I := Sec10CylModel) (M := Sec10Cyl) y :=
  fun y => Tensor0SBundle.metricTensorField (I := Sec10CylModel) (M := Sec10Cyl) G y -
    Tensor0SBundle.metricTensorField (I := Sec10CylModel) (M := Sec10Cyl) Q y

/-- The `C^k` norm `‖G - Q‖_{C^k(K)}` of the metric difference `K = G - Q`, measured in the
reference metric `Q` on a tube `K` (`paper/generic-type-i.tex:13375--13378`). -/
noncomputable def earlySeedMetricDiffCkNorm
    (G Q : SmoothRiemannianMetric Sec10CylModel Sec10Cyl) (k : ℕ) (K : Set Sec10Cyl) : ℝ≥0∞ :=
  ⨆ a ∈ Finset.range (k + 1),
    ⨆ x ∈ K, ENNReal.ofReal
      (DifferentialGeometry.CheegerGromovCompactness.metricDerivNorm (I := Sec10CylModel)
        (M := Sec10Cyl) a G Q Q x)

/-- The actual nonlinear scalar measurement `M_η = ∫ η [R(G) - R(Q)] dμ` of
`paper:14300--14305`. -/
noncomputable def earlySeedActualScalarMeasure
    (G : SmoothRiemannianMetric Sec10CylModel Sec10Cyl) (η : Sec10Cyl → ℝ)
    (Q : SmoothRiemannianMetric Sec10CylModel Sec10Cyl) : ℝ :=
  ∫ y, η y *
    (metricScalarAt (I := Sec10CylModel) (M := Sec10Cyl) G y -
      metricScalarAt (I := Sec10CylModel) (M := Sec10Cyl) Q y)
    ∂cylinderGaussianMeasure

/-- The scalar shift equation `∫ ρ R(Q_S(b)) dμ = ∫ ρ R(G_S) dμ` of
`paper:14324--14330`. -/
def earlySeedScalarShiftEquation
    (G : SmoothRiemannianMetric Sec10CylModel Sec10Cyl) (ρ : Sec10Cyl → ℝ)
    (Q : SmoothRiemannianMetric Sec10CylModel Sec10Cyl) : Prop :=
  (∫ y, ρ y * metricScalarAt (I := Sec10CylModel) (M := Sec10Cyl) Q y
      ∂cylinderGaussianMeasure) =
    (∫ y, ρ y * metricScalarAt (I := Sec10CylModel) (M := Sec10Cyl) G y
      ∂cylinderGaussianMeasure)

/-- The closed spacetime reference tube
`{(s, y) | J ≤ s ≤ S* + 1 ∧ |y.2| ≤ rfac * s^m0}` (`paper/generic-type-i.tex:9518, 13800`). -/
def earlySeedSpacetimeTube (J Sstar rfac m0 : ℝ) : Set (ℝ × Sec10Cyl) :=
  {q : ℝ × Sec10Cyl | q.1 ∈ Set.Icc J (Sstar + 1) ∧ q.2 ∈ tube (rfac * q.1 ^ m0)}

/-- Common chart bounds and onset `J` for a supplied reference chart family
`Ccharts : EarlySeedCharts S` on `[0, T)` (`paper/generic-type-i.tex:9518--9526,
13316--13324, 13364--13369`):
* quotient `q` matching `Sec05RestHasCylindricalTangent`;
* fixed standard scaled cutoff `standardCutoffProfile.fn (y.2 / s^m0)` on `s > 0`;
* joint smoothness `(s, y) ↦ (Ccharts.chart s).toFun y` on an open neighborhood of the
  growing spacetime tube `{(s, y) | J ≤ s ∧ |y.2| ≤ rfac * s^m0}` (`paper:9518`);
* material velocity `Vc = (dF_s)^{-1} ∂_s F_s` and its metric-dual one-form `Vfc`
  representing `Vc - modelVelocity`;
* for all `s ≥ J` on `tube (rfac * s^m0)` (`rfac > 1`): quotient-tube embedding,
  `C^{k0}` metric accuracy, `C^{k0 - 1}` velocity accuracy, and `H_3`-center distance `≤ c0`.
Notice this depends ONLY on the reference chart family and imposes NO assumption on
`D.unitConstant` or `D.uniformRate` (those are conclusions of the uniform linear
proposition `PropProperEarlySeedLinearUniformStatement`). -/
def HasUniformReferenceChartBounds
    {S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ} (z : TerminalKernel (S := S) (K := K))
    (q : Sec10CylinderQuotient) (Ccharts : EarlySeedCharts (S := S))
    (J rfac m0 p0 c0 : ℝ) (k0 : ℕ) : Prop :=
  Sec05RestHasCylindricalTangent (S := S) (K := K) (T := T) (hT := hT) z q.toCylinderKind ∧
    Real.exp (-J) ≤ T ∧
    (∀ s : ℝ, (Ccharts.chart s).quotient = q) ∧
    Ccharts.m0 = m0 ∧ Ccharts.p0 = p0 ∧ Ccharts.c0 = c0 ∧
    (∀ s : ℝ, 0 < s → ∀ y : Sec10Cyl,
      Ccharts.cutoff s y = standardCutoffProfile.fn (y.2 / s ^ m0)) ∧
    (∃ U : Set (ℝ × Sec10Cyl), IsOpen U ∧
      {p : ℝ × Sec10Cyl | J ≤ p.1 ∧ p.2 ∈ tube (rfac * p.1 ^ m0)} ⊆ U ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod Sec10CylModel) I3 ∞
        (fun p : ℝ × Sec10Cyl => (Ccharts.chart p.1).toFun p.2) U) ∧
    ∃ (Vc : ℝ → (y : Sec10Cyl) → TangentSpace Sec10CylModel y)
      (Vfc : ℝ → Tensor0SBundle.Tensor0SField (𝕜 := ℝ) (E := CylinderModelSpace)
        (H := CylH) (I := Sec10CylModel) (M := Sec10Cyl) (n := (∞ : WithTop ℕ∞)) 1),
      IsMaterialVelocity (fun s => (Ccharts.chart s).toFun) Vc ∧
      (∀ (s : ℝ) (y : Sec10Cyl) (w : TangentSpace Sec10CylModel y),
        Vfc s y (fun _ => w) =
          (scaledChartMetric (Ccharts.chart s) (S.base.metric (T - Real.exp (-s))) s).inner y
            (Vc s y - modelVelocity y) w) ∧
      ∀ s : ℝ, J ≤ s →
        Sec10QuotientTubeEmbedding (Ccharts.chart s) (rfac * s ^ m0) ∧
        metricCkError
          (scaledChartMetric (Ccharts.chart s) (S.base.metric (T - Real.exp (-s))) s)
          k0 (tube (rfac * s ^ m0)) ≤ ENNReal.ofReal (c0 * s ^ (-p0)) ∧
        velocityCkError
          (scaledChartMetric (Ccharts.chart s) (S.base.metric (T - Real.exp (-s))) s)
          (Vfc s) (k0 - 1) (tube (rfac * s ^ m0)) ≤ ENNReal.ofReal (c0 * s ^ (-p0)) ∧
        (∀ p : M, Sec10IsH3CenterAt (S := S) (K := K) z (T - Real.exp (-s)) p →
          ∃ y : Sec10Cyl, y.2 = 0 ∧
            riemannianEDistOf (I := I3) (rescaledFlowMetric (S := S) s) p
              ((Ccharts.chart s).toFun y) ≤ ENNReal.ofReal c0)

/-- Every rescaled time `s ≥ J` in a reference chart family with `HasUniformReferenceChartBounds`
evaluates the flow at a valid time `T - e^{-s} ∈ [0, T)`. -/
theorem HasUniformReferenceChartBounds.rescaled_time_mem_Ico
    {S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ} {z : TerminalKernel (S := S) (K := K)}
    {q : Sec10CylinderQuotient} {Ccharts : EarlySeedCharts (S := S)}
    {J rfac m0 p0 c0 : ℝ} {k0 : ℕ}
    (hU : HasUniformReferenceChartBounds (T := T) (hT := hT) z q Ccharts J rfac m0 p0 c0 k0)
    {s : ℝ} (hs : J ≤ s) :
    T - Real.exp (-s) ∈ Set.Ico 0 T :=
  earlySeed_rescaled_time_mem_Ico hU.2.1 hs

/-- Extracting the local joint spacetime smoothness certificate on an open neighborhood of the
late cutoff support `{(s, y) | J ≤ s ∧ |y.2| ≤ s ^ Ccharts.m0}` directly from
`HasUniformReferenceChartBounds` (`paper/generic-type-i.tex:9517`). -/
theorem HasUniformReferenceChartBounds.charts_local_smooth
    {S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ} {z : TerminalKernel (S := S) (K := K)}
    {q : Sec10CylinderQuotient} {Ccharts : EarlySeedCharts (S := S)}
    {J rfac m0 p0 c0 : ℝ} {k0 : ℕ}
    (hJ : 0 < J) (hrfac : 1 < rfac)
    (hU : HasUniformReferenceChartBounds (T := T) (hT := hT) z q Ccharts J rfac m0 p0 c0 k0) :
    ∃ U : Set (ℝ × Sec10Cyl), IsOpen U ∧
      {p : ℝ × Sec10Cyl | J ≤ p.1 ∧ p.2 ∈ tube (p.1 ^ Ccharts.m0)} ⊆ U ∧
      SmoothChartFamilyOn Ccharts.chart U := by
  obtain ⟨_, _, _, hm0, _, _, _, ⟨U, hU_open, hU_cov, hU_sm⟩, _⟩ := hU
  refine ⟨U, hU_open, fun p hp => hU_cov ⟨hp.1, ?_⟩, hU_sm⟩
  have hs_pos : 0 < p.1 := lt_of_lt_of_le hJ hp.1
  have hpow_pos : 0 < p.1 ^ m0 := Real.rpow_pos_of_pos hs_pos m0
  have hle : p.1 ^ Ccharts.m0 ≤ rfac * p.1 ^ m0 := by
    rw [hm0]
    nlinarith
  exact le_trans hp.2 hle

/-- Common chart bounds and onset `J` for a reference early-seed datum `D` on the
normalized lifespan `[0, 1)` (`paper/generic-type-i.tex:9518--9526, 13331--13332,
13364--13369`), stated purely on `D.charts` without assuming `D.unitConstant ≤ c0`. -/
def HasUniformEarlySeedChartBounds
    {S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 1 zero_lt_one)}
    {K : M → ℝ → M → ℝ → ℝ} {z : TerminalKernel (S := S) (K := K)}
    (D : ProperEarlySeedData (M := M) (S := S) K z)
    (q : Sec10CylinderQuotient) (J rfac m0 p0 c0 : ℝ) (k0 : ℕ) : Prop :=
  D.tangent = q ∧
    HasUniformReferenceChartBounds (T := 1) (hT := zero_lt_one) z q D.charts J rfac m0 p0 c0 k0

/-- The single Bamler--Kleiner comparison map `Ψ` of `prop:proper-early-seed` and
`cor:initial-synchronous-observations` (`paper/generic-type-i.tex:13334, 13370--13379,
13800--13810`) between two normalized-lifespan (`T = 1`) flows `S` and `S'`, lifted to the
canonically orientable double cover `OrientationDoubleCover M` so that nonorientable `M`
is supported without requiring the nonlinear comparison `Ψ` to commute with the deck
involution:
* continuously chosen lift `Fhat s : Sec10Cyl → OrientationDoubleCover M` jointly smooth on
  an open neighborhood `tubeNbhd` of the spacetime tube `earlySeedSpacetimeTube J S* rfac m0`
  (`paper:9518, 13800`), with projection and lifted quotient behavior restricted to that
  tube domain (one sheet on `.product` and `.reflected`; the full product cover `S² × ℝ`
  intertwining `(-ω, x)` with `tangentOrientationDeck` on `.untwisted` `ℝP² × ℝ`);
* time-slice partial diffeomorphisms `psi t : dom t → tgt t` on `OrientationDoubleCover M`
  over `[0, 1 - e^{-(S*+1)}]`, with spacetime domains relatively open in
  `[0, 1 - e^{-(S*+1)}] × OrientationDoubleCover M`;
* initial identity `psi 0 = id` enforced as a genuine time trace via joint continuity
  `psi_continuousOn` and `psi_inv_continuousOn` up to both `t = 0` and the upper endpoint
  `t = 1 - e^{-(S*+1)}` (`EarlySeedBKComparison.psi_inv_tendsto_id_zero`);
* inverse `psi_t⁻¹` smooth on `(0, 1 - e^{-(S*+1)}]` and solving the upstairs harmonic map
  heat flow `∂_t (psi_t⁻¹) = τ_{gLift'(t), gLift(t)}(psi_t⁻¹)` (including left-derivative
  compatibility at `t = 1 - e^{-(S*+1)}`);
* `dom (1 - e^{-s})` containing `Fhat s '' tube (rfac * s^m0)` for all `J ≤ s ≤ S* + 1`;
* pulled-back comparison metric `G s` on `Sec10Cyl` pinned to the upstairs pullback
  `e^s Fhat_s^*(psi_{t_s}^* (pullbackCoverMetric (S'.base.metric t_s)))` on the open
  set `{y | (s, y) ∈ tubeNbhd ∧ Fhat s y ∈ dom (t_s)}`. -/
structure EarlySeedBKComparison
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 1 zero_lt_one))
    (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel (S := S) (K := K))
    (D : ProperEarlySeedData (M := M) (S := S) K z)
    (S' : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 1 zero_lt_one))
    (J rfac Sstar : ℝ) where
  /-- Open neighborhood of the spacetime tube `earlySeedSpacetimeTube J Sstar rfac m0` on
  which the lifted chart `Fhat` is defined and jointly smooth (`paper:9518, 13800`). -/
  tubeNbhd : Set (ℝ × Sec10Cyl)
  tubeNbhd_open : IsOpen tubeNbhd
  tube_sub_nbhd : earlySeedSpacetimeTube J Sstar rfac D.charts.m0 ⊆ tubeNbhd
  /-- Continuously chosen lift of `D.charts.chart` to `OrientationDoubleCover M` on `tubeNbhd`. -/
  Fhat : ℝ → Sec10Cyl → OrientationDoubleCover M
  Fhat_smoothOn : ContMDiffOn (𝓘(ℝ, ℝ).prod Sec10CylModel) I3 ∞
    (fun q : ℝ × Sec10Cyl => Fhat q.1 q.2) tubeNbhd
  Fhat_proj : ∀ q ∈ tubeNbhd,
    orientationDoubleCoverProj M (Fhat q.1 q.2) = (D.charts.chart q.1).toFun q.2
  /-- Lifted quotient behavior of `Fhat` restricted to `tube (rfac * s^m0)` (`paper:13800`):
  injective on one sheet for `.product`, same reflected quotient on one sheet for
  `.reflected`, and injective on the full product cover `S² × ℝ` intertwining `(-ω, x)`
  with `tangentOrientationDeck` for `.untwisted` (`ℝP² × ℝ`). -/
  Fhat_lifted_quotient : ∀ s ∈ Set.Icc J (Sstar + 1),
    match D.tangent with
    | .product =>
        ∀ y₁ ∈ tube (rfac * s ^ D.charts.m0), ∀ y₂ ∈ tube (rfac * s ^ D.charts.m0),
          Fhat s y₁ = Fhat s y₂ → y₁ = y₂
    | .reflected =>
        (∀ y ∈ tube (rfac * s ^ D.charts.m0),
          Fhat s (Sec10CylinderQuotient.act .reflected y) = Fhat s y) ∧
        (∀ y₁ ∈ tube (rfac * s ^ D.charts.m0), ∀ y₂ ∈ tube (rfac * s ^ D.charts.m0),
          Fhat s y₁ = Fhat s y₂ →
            y₁ = y₂ ∨ y₁ = Sec10CylinderQuotient.act .reflected y₂)
    | .untwisted =>
        (∀ y ∈ tube (rfac * s ^ D.charts.m0),
          Fhat s (Sec10CylinderQuotient.act .untwisted y) =
            DifferentialGeometry.Topology.Manifold.tangentOrientationDeck (M := M)
              threeSpace_finrank (Fhat s y)) ∧
        (∀ y₁ ∈ tube (rfac * s ^ D.charts.m0), ∀ y₂ ∈ tube (rfac * s ^ D.charts.m0),
          Fhat s y₁ = Fhat s y₂ → y₁ = y₂)
  /-- Upstairs comparison partial diffeomorphisms on `OrientationDoubleCover M` (need NOT
  commute with `tangentOrientationDeck`, `paper:13800`). -/
  psi : ℝ → PartialDiffeomorph I3 I3 (OrientationDoubleCover M) (OrientationDoubleCover M) ∞
  dom : ℝ → Set (OrientationDoubleCover M)
  tgt : ℝ → Set (OrientationDoubleCover M)
  dom_open : ∀ t ∈ Set.Icc (0 : ℝ) (1 - Real.exp (-(Sstar + 1))), IsOpen (dom t)
  tgt_open : ∀ t ∈ Set.Icc (0 : ℝ) (1 - Real.exp (-(Sstar + 1))), IsOpen (tgt t)
  dom_sub_source : ∀ t ∈ Set.Icc (0 : ℝ) (1 - Real.exp (-(Sstar + 1))),
    dom t ⊆ (psi t).source
  tgt_sub_target : ∀ t ∈ Set.Icc (0 : ℝ) (1 - Real.exp (-(Sstar + 1))),
    tgt t ⊆ (psi t).target
  image_dom : ∀ t ∈ Set.Icc (0 : ℝ) (1 - Real.exp (-(Sstar + 1))),
    (psi t) '' dom t = tgt t
  image_tgt : ∀ t ∈ Set.Icc (0 : ℝ) (1 - Real.exp (-(Sstar + 1))),
    (psi t).symm '' tgt t = dom t
  /-- Spacetime source domain is relatively open in `[0, t_{S*+1}] × OrientationDoubleCover M`. -/
  dom_spacetime_relOpen :
    ∃ W : Set (ℝ × OrientationDoubleCover M), IsOpen W ∧
      {q : ℝ × OrientationDoubleCover M |
        q.1 ∈ Set.Icc (0 : ℝ) (1 - Real.exp (-(Sstar + 1))) ∧ q.2 ∈ dom q.1} =
        W ∩ (Set.Icc (0 : ℝ) (1 - Real.exp (-(Sstar + 1))) ×ˢ Set.univ)
  /-- Spacetime target domain is relatively open in `[0, t_{S*+1}] × OrientationDoubleCover M`. -/
  tgt_spacetime_relOpen :
    ∃ W' : Set (ℝ × OrientationDoubleCover M), IsOpen W' ∧
      {q : ℝ × OrientationDoubleCover M |
        q.1 ∈ Set.Icc (0 : ℝ) (1 - Real.exp (-(Sstar + 1))) ∧ q.2 ∈ tgt q.1} =
        W' ∩ (Set.Icc (0 : ℝ) (1 - Real.exp (-(Sstar + 1))) ×ˢ Set.univ)
  /-- Initial identity `Ψ_0 = id` on all of `OrientationDoubleCover M`. -/
  dom_zero : dom 0 = Set.univ
  tgt_zero : tgt 0 = Set.univ
  psi_zero : ∀ x : OrientationDoubleCover M, psi 0 x = x
  /-- Joint continuity of `(t, x) ↦ Ψ_t(x)` up to BOTH `t = 0` and the upper endpoint
  `t = 1 - e^{-(S*+1)}` on the closed-slab spacetime source domain. -/
  psi_continuousOn :
    ContinuousOn (fun q : ℝ × OrientationDoubleCover M => psi q.1 q.2)
      {q : ℝ × OrientationDoubleCover M |
        q.1 ∈ Set.Icc (0 : ℝ) (1 - Real.exp (-(Sstar + 1))) ∧ q.2 ∈ dom q.1}
  /-- Joint continuity of `(t, y) ↦ Ψ_t⁻¹(y)` up to BOTH `t = 0` and the upper endpoint
  `t = 1 - e^{-(S*+1)}` on the closed-slab spacetime target domain (`paper:13807`). -/
  psi_inv_continuousOn :
    ContinuousOn (fun q : ℝ × OrientationDoubleCover M => (psi q.1).symm q.2)
      {q : ℝ × OrientationDoubleCover M |
        q.1 ∈ Set.Icc (0 : ℝ) (1 - Real.exp (-(Sstar + 1))) ∧ q.2 ∈ tgt q.1}
  /-- Joint smoothness of `(t, y) ↦ Ψ_t⁻¹(y)` on the positive-time spacetime target domain
  `(0, 1 - e^{-(S*+1)}]`. -/
  psi_inv_smoothOn :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I3) I3 ∞
      (fun q : ℝ × OrientationDoubleCover M => (psi q.1).symm q.2)
      {q : ℝ × OrientationDoubleCover M |
        q.1 ∈ Set.Ioc (0 : ℝ) (1 - Real.exp (-(Sstar + 1))) ∧ q.2 ∈ tgt q.1}
  /-- Upstairs inverse harmonic map heat flow
  `∂_t (Ψ_t⁻¹)(y) = τ_{gLift'(t), gLift(t)}(Ψ_t⁻¹)(y)` on `(0, 1 - e^{-(S*+1)}]`, using
  `HasMFDerivWithinAt` on `[0, 1 - e^{-(S*+1)}]` so that it gives the ordinary derivative
  on `(0, 1 - e^{-(S*+1)})` AND left-derivative compatibility at the upper endpoint
  `1 - e^{-(S*+1)}` (`paper:13374, 13807`). -/
  psi_inv_hmhf :
    ∀ t ∈ Set.Ioc (0 : ℝ) (1 - Real.exp (-(Sstar + 1))), ∀ y ∈ tgt t,
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) I3 (fun t' : ℝ => (psi t').symm y)
        (Set.Icc (0 : ℝ) (1 - Real.exp (-(Sstar + 1)))) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight
          (tensionVecGen
            (pullbackCoverMetric (S'.base.metric t))
            (pullbackCoverMetric (S.base.metric t))
            (fun w => (psi t).symm w) y))
  /-- Upstairs domain coverage of the lifted reference tube `Fhat s '' tube (rfac * s^m0)`
  for all `J ≤ s ≤ S* + 1` (`paper:13372--13373, 13800`). -/
  covers_tube : ∀ s ∈ Set.Icc J (Sstar + 1), ∀ y ∈ tube (rfac * s ^ D.charts.m0),
    Fhat s y ∈ dom (1 - Real.exp (-s))
  /-- Pulled-back comparison metric `G_s` on `Sec10Cyl`, pinned to the exact upstairs
  pullback `e^s Fhat_s^*(Ψ_{t_s}^* gLift'(t_s))` on
  `{y | (s, y) ∈ tubeNbhd ∧ Fhat s y ∈ dom (t_s)}`. -/
  G : ℝ → SmoothRiemannianMetric Sec10CylModel Sec10Cyl
  G_eq_on_dom : ∀ s ∈ Set.Icc J (Sstar + 1), ∀ y : Sec10Cyl,
    (s, y) ∈ tubeNbhd → Fhat s y ∈ dom (1 - Real.exp (-s)) →
    ∀ u v : TangentSpace Sec10CylModel y,
      (G s).inner y u v =
        Real.exp s *
          (pullbackCoverMetric (S'.base.metric (1 - Real.exp (-s)))).inner
            ((psi (1 - Real.exp (-s))) (Fhat s y))
            (mfderiv I3 I3 (psi (1 - Real.exp (-s))) (Fhat s y)
              (mfderiv Sec10CylModel I3 (Fhat s) y u))
            (mfderiv I3 I3 (psi (1 - Real.exp (-s))) (Fhat s y)
              (mfderiv Sec10CylModel I3 (Fhat s) y v))

/-- Time-trace at `t = 0`: the inverse BK comparison `Ψ_t⁻¹(y)` tends to `y` as `t ↘ 0`
(`paper/generic-type-i.tex:13807`), ruling out any instantaneous jump at time zero. -/
theorem EarlySeedBKComparison.psi_inv_tendsto_id_zero
    {S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 1 zero_lt_one)}
    {K : M → ℝ → M → ℝ → ℝ} {z : TerminalKernel (S := S) (K := K)}
    {D : ProperEarlySeedData (M := M) (S := S) K z}
    {S' : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 1 zero_lt_one)}
    {J rfac Sstar : ℝ}
    (comp : EarlySeedBKComparison (M := M) S K z D S' J rfac Sstar)
    (hS : -1 < Sstar) (y : OrientationDoubleCover M) :
    Tendsto (fun t : ℝ => (comp.psi t).symm y) (𝓝[≥] (0 : ℝ)) (𝓝 y) := by
  set tU : ℝ := 1 - Real.exp (-(Sstar + 1))
  have htU_pos : 0 < tU := by
    have hexp : Real.exp (-(Sstar + 1)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) tU := ⟨le_rfl, htU_pos.le⟩
  have hy_dom0 : y ∈ (comp.psi 0).source := by
    apply comp.dom_sub_source 0 h0_mem
    rw [comp.dom_zero]
    trivial
  have hsymm0 : (comp.psi 0).symm y = y := by
    calc
      (comp.psi 0).symm y = (comp.psi 0).symm ((comp.psi 0) y) := by rw [comp.psi_zero y]
      _ = y := (comp.psi 0).left_inv hy_dom0
  set stTgt : Set (ℝ × OrientationDoubleCover M) :=
    {q : ℝ × OrientationDoubleCover M | q.1 ∈ Set.Icc (0 : ℝ) tU ∧ q.2 ∈ comp.tgt q.1}
  have h0y_mem : ((0 : ℝ), y) ∈ stTgt := by
    refine ⟨h0_mem, ?_⟩
    rw [comp.tgt_zero]
    trivial
  obtain ⟨W', hW'_open, hW'_eq⟩ := comp.tgt_spacetime_relOpen
  have h0y_W' : ((0 : ℝ), y) ∈ W' := by
    have hmem : ((0 : ℝ), y) ∈ W' ∩ (Set.Icc (0 : ℝ) tU ×ˢ Set.univ) := by
      rwa [← hW'_eq]
    exact hmem.1
  have hcont_at : ContinuousWithinAt
      (fun q : ℝ × OrientationDoubleCover M => (comp.psi q.1).symm q.2) stTgt ((0 : ℝ), y) :=
    comp.psi_inv_continuousOn ((0 : ℝ), y) h0y_mem
  have hmap : Tendsto (fun t : ℝ => (t, y)) (𝓝[≥] (0 : ℝ)) (𝓝[stTgt] ((0 : ℝ), y)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨(continuous_id.prodMk continuous_const).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds, ?_⟩
    have hpre : (fun t : ℝ => (t, y)) ⁻¹' W' ∈ 𝓝 (0 : ℝ) :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
        (hW'_open.mem_nhds h0y_W')
    filter_upwards [nhdsWithin_le_nhds hpre, nhdsWithin_le_nhds (Iio_mem_nhds htU_pos),
      self_mem_nhdsWithin] with t htW htlt htge
    have hpair : (t, y) ∈ W' ∩ (Set.Icc (0 : ℝ) tU ×ˢ Set.univ) :=
      ⟨htW, ⟨⟨htge, htlt.le⟩, trivial⟩⟩
    rwa [← hW'_eq] at hpair
  have hcomp : Tendsto (fun t : ℝ => (comp.psi t).symm y) (𝓝[≥] (0 : ℝ))
      (𝓝 ((comp.psi 0).symm y)) := hcont_at.tendsto.comp hmap
  rwa [hsymm0] at hcomp

/-- Upper-endpoint time-trace compatibility: at the upper slice `t_U = 1 - e^{-(S*+1)}`,
`(comp.psi t).symm y` tends to `(comp.psi t_U).symm y` as `t ↗ t_U` for every `y ∈ tgt t_U`. -/
theorem EarlySeedBKComparison.psi_inv_tendsto_upper
    {S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 1 zero_lt_one)}
    {K : M → ℝ → M → ℝ → ℝ} {z : TerminalKernel (S := S) (K := K)}
    {D : ProperEarlySeedData (M := M) (S := S) K z}
    {S' : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 1 zero_lt_one)}
    {J rfac Sstar : ℝ}
    (comp : EarlySeedBKComparison (M := M) S K z D S' J rfac Sstar)
    (hS : -1 < Sstar) {y : OrientationDoubleCover M}
    (hy : y ∈ comp.tgt (1 - Real.exp (-(Sstar + 1)))) :
    Tendsto (fun t : ℝ => (comp.psi t).symm y)
      (𝓝[≤] (1 - Real.exp (-(Sstar + 1))))
      (𝓝 ((comp.psi (1 - Real.exp (-(Sstar + 1)))).symm y)) := by
  set tU : ℝ := 1 - Real.exp (-(Sstar + 1))
  have htU_pos : 0 < tU := by
    have hexp : Real.exp (-(Sstar + 1)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  set stTgt : Set (ℝ × OrientationDoubleCover M) :=
    {q : ℝ × OrientationDoubleCover M | q.1 ∈ Set.Icc (0 : ℝ) tU ∧ q.2 ∈ comp.tgt q.1}
  have htUy_mem : (tU, y) ∈ stTgt := ⟨⟨htU_pos.le, le_rfl⟩, hy⟩
  obtain ⟨W', hW'_open, hW'_eq⟩ := comp.tgt_spacetime_relOpen
  have htUy_W' : (tU, y) ∈ W' := by
    have hmem : (tU, y) ∈ W' ∩ (Set.Icc (0 : ℝ) tU ×ˢ Set.univ) := by
      rwa [← hW'_eq]
    exact hmem.1
  have hcont_at : ContinuousWithinAt
      (fun q : ℝ × OrientationDoubleCover M => (comp.psi q.1).symm q.2) stTgt (tU, y) :=
    comp.psi_inv_continuousOn (tU, y) htUy_mem
  have hmap : Tendsto (fun t : ℝ => (t, y)) (𝓝[≤] tU) (𝓝[stTgt] (tU, y)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨(continuous_id.prodMk continuous_const).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds, ?_⟩
    have hpre : (fun t : ℝ => (t, y)) ⁻¹' W' ∈ 𝓝 tU :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
        (hW'_open.mem_nhds htUy_W')
    filter_upwards [nhdsWithin_le_nhds hpre, nhdsWithin_le_nhds (Ioi_mem_nhds htU_pos),
      self_mem_nhdsWithin] with t htW htgt htle
    have hpair : (t, y) ∈ W' ∩ (Set.Icc (0 : ℝ) tU ×ˢ Set.univ) :=
      ⟨htW, ⟨⟨htgt.le, htle⟩, trivial⟩⟩
    rwa [← hW'_eq] at hpair
  exact hcont_at.tendsto.comp hmap

/-- The nonlinear estimates of `prop:proper-early-seed` (`paper/generic-type-i.tex:13335--13349,
13375--13378`) satisfied by a single BK comparison `comp` and tensor shift `b`:
* `|b| ≤ 1/4`, `|b| ≤ Cb γ e^S`, and exact shifted orthogonality `(χ_S [G_S - Q_S(b)], e_0) = 0`;
* `C^k` tube estimates `‖K(s)‖_{C^k} ≤ C_k γ e^{E s}` on `tube (rfac * s^m0)` for `J ≤ s ≤ S + 1`;
* clock and shape coefficient expansions `eq:proper-early-clock-shape`;
* strong `H`-expansion for the projected unshifted tensor `v_S(K_γ)` (`paper:13339`);
* strong `H`-expansion for the shifted tensor `χ_S [G_S - Q_S(b)]` itself (`paper:13343--13344`);
* shifted scalar finite-difference expansion `eq:proper-early-scalar` (`paper:13348`).
Carrying this shared predicate into `CorInitialSynchronousObservationsNonlinearStatement`
ensures both statements measure the exact same BK comparison `comp` and shift `b`. -/
def SatisfiesEarlySeedNonlinearEstimates
    {S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 1 zero_lt_one)}
    {K : M → ℝ → M → ℝ → ℝ} {z : TerminalKernel (S := S) (K := K)}
    (D : ProperEarlySeedData (M := M) (S := S) K z)
    {S' : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 1 zero_lt_one)}
    (q : Sec10CylinderQuotient) (E J rfac Sstar γ Cb err : ℝ) (Ck : ℕ → ℝ)
    (ψ : Sec10Cyl → ℝ)
    (comp : EarlySeedBKComparison (M := M) S K z D S' J rfac Sstar) (b : ℝ) : Prop :=
  let vDiff : InitialTensor M :=
    metricAsTensor (S'.base.metric 0) - metricAsTensor (S.base.metric 0)
  let QS0 : SmoothRiemannianMetric Sec10CylModel Sec10Cyl := earlySeedShiftedMetric D Sstar 0
  let QSb : SmoothRiemannianMetric Sec10CylModel Sec10Cyl := earlySeedShiftedMetric D Sstar b
  let Kγ : (y : Sec10Cyl) → Tensor02At (I := Sec10CylModel) (M := Sec10Cyl) y :=
    earlySeedMetricDiff (comp.G Sstar) QS0
  |b| ≤ 1 / 4 ∧
  |b| ≤ Cb * γ * Real.exp Sstar ∧
  earlySeedL2Inner
    (fun y => D.charts.cutoff Sstar y • earlySeedMetricDiff (comp.G Sstar) QSb y)
    earlySeedE0 = 0 ∧
  (∀ (k : ℕ), ∀ s ∈ Set.Icc J (Sstar + 1),
    earlySeedMetricDiffCkNorm (comp.G s) (earlySeedShiftedMetric D s 0) k
      (tube (rfac * s ^ D.charts.m0)) ≤
      ENNReal.ofReal (Ck k * γ * Real.exp (E * s))) ∧
  |Real.exp (-Sstar) * earlySeedACoeff QS0 (D.charts.cutoff Sstar) Kγ - D.Tfun vDiff| ≤
    err * γ ∧
  |Real.exp (-(earlyLambda q) * Sstar) *
      earlySeedLCoeff q (earlySeedV QS0 (D.charts.cutoff Sstar) Kγ) - D.Lfun vDiff| ≤
    err * γ ∧
  ENNReal.ofReal (earlySeedL2Norm (fun y =>
    Real.exp (-(earlyLambda q) * Sstar) •
        earlySeedV QS0 (D.charts.cutoff Sstar) Kγ y -
      earlySeedShapeLimit q D.Lfun D.cfun vDiff y)) ≤
    ENNReal.ofReal (err * γ) ∧
  ENNReal.ofReal (earlySeedL2Norm (fun y =>
    Real.exp (-(earlyLambda q) * Sstar) •
        (D.charts.cutoff Sstar y • earlySeedMetricDiff (comp.G Sstar) QSb y) -
      earlySeedShapeLimit q D.Lfun D.cfun vDiff y)) ≤
    ENNReal.ofReal (err * γ) ∧
  |Real.exp (-(earlyLambda q) * Sstar) *
      earlySeedActualScalarMeasure (comp.G Sstar) ψ QSb - D.Lfun vDiff| ≤
    err * γ

/-- Proposition `prop:proper-early-seed` (`paper/generic-type-i.tex`, lines 13287--13325):
for a smooth closed three-dimensional Ricci flow `S` on `[0, T)` with conjugate heat kernel `K`
and a fast cylindrical terminal kernel `z` (`IsFastEndpoint`), the early-seed functionals,
linearized response limits, and uniform tensor/unit-interval rates exist.  The fast-endpoint
and closed-heat-kernel hypotheses are those of the paper; they exclude the static flat-torus
counterexample. -/
def PropProperEarlySeedLinearStatement
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel (S := S) (K := K)) : Prop :=
  IsSolutionOn (I := I3) S →
    IsClosedRicciFlowHeatKernel (S := S) (K := K) →
    IsFastEndpoint (S := S) (K := K) z →
    Nonempty (ProperEarlySeedData (M := M) (S := S) K z)

/-- Uniform-over-compact-family linear estimates of `prop:proper-early-seed`
(`paper/generic-type-i.tex:13182, 13314--13325, 13385`): there exist universal (flow- and
family-independent) sufficiently large thresholds `rfacMin m0 > 1`, `pMin m0 > 2`, and
`kMin m0 ≥ 4` for each fixed integer `m0 ≥ 2` ("one choice works throughout") such that for
every horizon `T > 0`, quotient model `q`, compact family `𝒦` of initial metrics existing on
`[0, T)`, and common chart bounds and onset `(J, rfac, m0, p0, c0, k0)` with `0 < J`,
`e^{-J} ≤ T` (so every `s ≥ J` evaluates the flow at `T - e^{-s} ∈ [0, T)`), integer `m0 ≥ 2`,
`rfac ≥ rfacMin m0`, `p0 ≥ pMin m0`, and `k0 ≥ kMin m0`, there exist ONE uniform decay rate
`ω₁(s) → 0` and ONE uniform constant `C ≥ 0` such that EVERY flow `(S, K, z)` with `S(0) ∈ 𝒦`
and EVERY supplied reference chart family `Ccharts` satisfying `HasUniformReferenceChartBounds`
admits `ProperEarlySeedData` with `D.charts = Ccharts`, `D.onset = J`, `D.uniformRate = ω₁`,
and `D.unitConstant = C`. -/
def PropProperEarlySeedLinearUniformStatement
    (M : Type u) [TopologicalSpace M] [ChartedSpace M3 M] [IsManifold I3 ∞ M]
    [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M] [T2Space M] [T3Space M] : Prop :=
  letI : IsManifold I3 1 M :=
    IsManifold.of_le (I := I3) (M := M) (n := (∞ : ℕ∞ω)) (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  ∃ (rfacMin pMin : ℕ → ℝ) (kMin : ℕ → ℕ),
    (∀ m0 : ℕ, 2 ≤ m0 → 1 < rfacMin m0 ∧ 2 < pMin m0 ∧ 4 ≤ kMin m0) ∧
    ∀ (T : ℝ) (hT : 0 < T) (q : Sec10CylinderQuotient) (Kfam : Set (Met I3 M)),
      IsCompact Kfam →
      (∀ g ∈ Kfam, ENNReal.ofReal T ≤ maximalTime (I := I3) (M := M) g.toMetric) →
      ∀ (J rfac p0 c0 : ℝ) (m0 k0 : ℕ),
        0 < J → Real.exp (-J) ≤ T → 2 ≤ m0 → rfacMin m0 ≤ rfac →
          pMin m0 ≤ p0 → 0 ≤ c0 → kMin m0 ≤ k0 →
        ∃ (ω1 : ℝ → ℝ) (C : ℝ),
          (∀ s : ℝ, 0 ≤ ω1 s) ∧ Tendsto ω1 atTop (𝓝 0) ∧ 0 ≤ C ∧
          ∀ (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
            (K : M → ℝ → M → ℝ → ℝ)
            (z : TerminalKernel (S := S) (K := K))
            (Ccharts : EarlySeedCharts (S := S)),
            IsSolutionOn (I := I3) S →
            (⟨S.base.metric 0⟩ : Met I3 M) ∈ Kfam →
            IsClosedRicciFlowHeatKernel (S := S) (K := K) →
            IsFastEndpoint (S := S) (K := K) z →
            HasUniformReferenceChartBounds (T := T) (hT := hT) z q Ccharts
              J rfac (m0 : ℝ) p0 c0 k0 →
            ∃ D : ProperEarlySeedData (M := M) (S := S) K z,
              D.tangent = q ∧
              D.charts = Ccharts ∧
              D.onset = J ∧
              D.uniformRate = ω1 ∧
              D.unitConstant = C

/-- **Caller-level consumer of `PropProperEarlySeedLinearUniformStatement` (`s35`)**:
from `PropProperEarlySeedLinearUniformStatement`, a Ricci flow `S` with `hS : IsSolutionOn S`
starting in `Kfam`, a reference chart family `Ccharts` satisfying `HasUniformReferenceChartBounds`,
and ANY linearized solution `W : LinRicDeTurckSolution S v` with `c0NormAt (S.base.metric 0) v < ⊤`,
derives the genuine `EarlySeedSobolevV q`-valued `MemLp` membership, `eLpNorm` estimate, and
Bochner `L²([j, j+1]; V)` norm bound of `paper/generic-type-i.tex:13320` **WITHOUT supplying any
auxiliary `hGeom` hypothesis**. -/
theorem propProperEarlySeedLinearUniform_sobolev_l2_bound_consumer
    (M : Type u) [TopologicalSpace M] [ChartedSpace M3 M] [IsManifold I3 ∞ M]
    [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M] [T2Space M] [T3Space M]
    (hUnif : PropProperEarlySeedLinearUniformStatement (M := M)) :
    letI : IsManifold I3 1 M :=
      IsManifold.of_le (I := I3) (M := M) (n := (∞ : ℕ∞ω)) (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    ∃ (rfacMin pMin : ℕ → ℝ) (kMin : ℕ → ℕ),
      (∀ m0 : ℕ, 2 ≤ m0 → 1 < rfacMin m0 ∧ 2 < pMin m0 ∧ 4 ≤ kMin m0) ∧
      ∀ (T : ℝ) (hT : 0 < T) (q : Sec10CylinderQuotient) (Kfam : Set (Met I3 M)),
        IsCompact Kfam →
        (∀ g ∈ Kfam, ENNReal.ofReal T ≤ maximalTime (I := I3) (M := M) g.toMetric) →
        ∀ (J rfac p0 c0 : ℝ) (m0 k0 : ℕ),
          0 < J → Real.exp (-J) ≤ T → 2 ≤ m0 → rfacMin m0 ≤ rfac →
            pMin m0 ≤ p0 → 0 ≤ c0 → kMin m0 ≤ k0 →
          ∃ C : ℝ, 0 ≤ C ∧
            ∀ (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
              (K : M → ℝ → M → ℝ → ℝ)
              (z : TerminalKernel (S := S) (K := K))
              (Ccharts : EarlySeedCharts (S := S)),
              IsSolutionOn (I := I3) S →
              (⟨S.base.metric 0⟩ : Met I3 M) ∈ Kfam →
              IsClosedRicciFlowHeatKernel (S := S) (K := K) →
              IsFastEndpoint (S := S) (K := K) z →
              HasUniformReferenceChartBounds (T := T) (hT := hT) z q Ccharts
                J rfac (m0 : ℝ) p0 c0 k0 →
              ∀ (j : ℤ), J ≤ (j : ℝ) →
                ∀ {v : InitialTensor M}, c0NormAt (S.base.metric 0) v < ⊤ →
                  ∀ (W : LinRicDeTurckSolution (S := S) v),
                    let u := earlySeedSobolevTrajectory (S := S) q Ccharts W
                    let μJ := volume.restrict (Set.Icc (j : ℝ) ((j : ℝ) + 1))
                    let B := ENNReal.ofReal (C * Real.exp (earlyLambda q * (j : ℝ))) *
                      c0NormAt (S.base.metric 0) v
                    MemLp u 2 μJ ∧
                    eLpNorm u 2 μJ ≤ B ∧
                    IntegrableOn (fun s => ‖u s‖ ^ 2) (Set.Icc (j : ℝ) ((j : ℝ) + 1)) ∧
                    ENNReal.ofReal
                      (Real.sqrt (∫ s in Set.Icc (j : ℝ) ((j : ℝ) + 1), ‖u s‖ ^ 2)) ≤ B := by
  let _ : IsManifold I3 1 M :=
    IsManifold.of_le (I := I3) (M := M) (n := (∞ : ℕ∞ω)) (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  obtain ⟨rfacMin, pMin, kMin, hMin, hAll⟩ := hUnif
  refine ⟨rfacMin, pMin, kMin, hMin, ?_⟩
  intro T hT q Kfam hKfam hKtime J rfac p0 c0 m0 k0 hJ hJT hm0 hrfac hp0 hc0 hk0
  obtain ⟨ω1, C, _hω1_nn, _hω1_lim, hC_nn, hInst⟩ :=
    hAll T hT q Kfam hKfam hKtime J rfac p0 c0 m0 k0 hJ hJT hm0 hrfac hp0 hc0 hk0
  refine ⟨C, hC_nn, ?_⟩
  intro S K z Ccharts hS hSmem hK hz hU j hj v hv W
  obtain ⟨D, hq, hCeq, hOn, _hRate, hUnit⟩ := hInst S K z Ccharts hS hSmem hK hz hU
  have hj_pos : 0 < (j : ℝ) := lt_of_lt_of_le hJ hj
  have hres := D.unit_interval_sobolev_memLp_and_l2_bound hS hj_pos (hOn.symm ▸ hj)
    (by simpa [D.g0_eq] using hv) W
  subst hq
  simpa [hCeq, hUnit, D.g0_eq] using hres

/-- The nonlinear two-flow comparison of `prop:proper-early-seed`
(`paper/generic-type-i.tex:13182, 13326--13385`), normalized to lifespan `T = 1` and
instantiated with the explicitly constructed normalized shape test `earlySeedStdPsi q`
(`earlySeedStdPair_isScalarTestPair q`, `paper:14148--14159`).  Universal (flow- and
family-independent) tube-size, accuracy, and finite-derivative-order thresholds
`(rfacMin m0, pMin m0, kMin m0)` for each fixed integer `m0 ≥ 2` are exposed outside all
flow/family quantifiers ("one choice works throughout", `paper:13182, 13385`).  All constants,
tube-bound constants `Ck`, regular-slab full-manifold thresholds `γslab`, and the `o(γ)`
modulus `modErr(γ) → 0` depend ONLY on the compact family `𝒦`, `B₀`, `E > 1` with
`E ≥ earlySeedBKThreshold`, `a`, the schedule bound, the model `q`, the onset `J > 0` (which
automatically satisfies `e^{-J} < 1 = T`), and the common chart bounds `(rfac, m0, p0, c0, k0)`
— NOT on the individual reference flow `(S, K, z, D)` or target flow `S'`.  Both `S` and `S'`
have maximal lifespan exactly one and belong to `𝒦`, and a single upstairs BK comparison `comp`
and shift `b` satisfy all estimates simultaneously. -/
def PropProperEarlySeedNonlinearStatement
    (M : Type u) [TopologicalSpace M] [ChartedSpace M3 M] [IsManifold I3 ∞ M]
    [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M] [T2Space M] [T3Space M] : Prop :=
  letI : IsManifold I3 1 M :=
    IsManifold.of_le (I := I3) (M := M) (n := (∞ : ℕ∞ω)) (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  ∃ (rfacMin pMin : ℕ → ℝ) (kMin : ℕ → ℕ),
    (∀ m0 : ℕ, 2 ≤ m0 → 1 < rfacMin m0 ∧ 2 < pMin m0 ∧ 4 ≤ kMin m0) ∧
    ∀ (gbg : SmoothRiemannianMetric I3 M) (q : Sec10CylinderQuotient)
      (Kfam : Set (Met I3 M)),
      IsCompact Kfam →
      (∀ g ∈ Kfam, (1 : ℝ≥0∞) ≤ maximalTime (I := I3) (M := M) g.toMetric) →
      ∀ (B0 : ℝ), 0 < B0 →
        ∀ (E : ℝ), 1 < E → earlySeedBKThreshold ≤ E →
          ∀ (a : ℝ), 0 < a → a < 1 / (E + 1 - earlyLambda q) →
            ∀ (sched : ℝ → ℝ),
              (∃ Cs : ℝ, ∀ γ : ℝ, γ ∈ Set.Ioo 0 1 →
                |sched γ - a * Real.log (1 / γ)| ≤ Cs) →
              ∀ (J rfac p0 c0 : ℝ) (m0 k0 : ℕ),
                0 < J → 2 ≤ m0 → rfacMin m0 ≤ rfac → pMin m0 ≤ p0 →
                  0 ≤ c0 → kMin m0 ≤ k0 →
                ∃ (γ0 Cb : ℝ) (Ck : ℕ → ℝ) (modErr : ℝ → ℝ) (γslab : ℝ → ℝ),
                  0 < γ0 ∧ 0 ≤ Cb ∧ (∀ k : ℕ, 0 ≤ Ck k) ∧
                  (∀ r : ℝ, 0 ≤ modErr r) ∧ Tendsto modErr (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
                  (∀ t0 ∈ Set.Ico (0 : ℝ) 1, 0 < γslab t0) ∧
                  ∀ (γ : ℝ), γ ∈ Set.Ioo 0 γ0 →
                    ∀ (S : SolutionOn (I := I3) (M := M)
                        (RealTimeInterval.closedOpen 0 1 zero_lt_one))
                      (K : M → ℝ → M → ℝ → ℝ)
                      (z : TerminalKernel (S := S) (K := K))
                      (D : ProperEarlySeedData (M := M) (S := S) K z),
                      IsSolutionOn (I := I3) S →
                      maximalTime (I := I3) (M := M) (S.base.metric 0) = (1 : ℝ≥0∞) →
                      (⟨S.base.metric 0⟩ : Met I3 M) ∈ Kfam →
                      IsClosedRicciFlowHeatKernel (S := S) (K := K) →
                      IsFastEndpoint (S := S) (K := K) z →
                      HasUniformEarlySeedChartBounds D q J rfac (m0 : ℝ) p0 c0 k0 →
                      ∀ (S' : SolutionOn (I := I3) (M := M)
                          (RealTimeInterval.closedOpen 0 1 zero_lt_one)),
                        IsSolutionOn (I := I3) S' →
                        maximalTime (I := I3) (M := M) (S'.base.metric 0) = (1 : ℝ≥0∞) →
                        (⟨S'.base.metric 0⟩ : Met I3 M) ∈ Kfam →
                        c0NormAt gbg
                            (metricAsTensor (S'.base.metric 0) -
                              metricAsTensor (S.base.metric 0)) ≤
                            ENNReal.ofReal (B0 * γ) →
                          ∃ (comp : EarlySeedBKComparison (M := M) S K z D S' J rfac (sched γ))
                            (b : ℝ),
                            SatisfiesEarlySeedNonlinearEstimates D q E J rfac (sched γ) γ
                              Cb (modErr γ) Ck (earlySeedStdPsi q) comp b ∧
                            (∀ t0 ∈ Set.Ico (0 : ℝ) 1, γ < γslab t0 →
                              ∀ t ∈ Set.Icc (0 : ℝ) t0,
                                comp.dom t = Set.univ ∧ comp.tgt t = Set.univ)

/-- The full proposition `prop:proper-early-seed`: per-endpoint linear response data
(`paper:13287--13313`), compact-family uniform linear estimates for supplied reference
charts (`paper:13314--13325`), and the uniform nonlinear two-flow comparison instantiated
with the constructed normalized shape test `earlySeedStdPsi q` (`paper:13326--13379`). -/
def PropProperEarlySeedStatement
    (M : Type u) [TopologicalSpace M] [ChartedSpace M3 M] [IsManifold I3 ∞ M]
    [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M] [T2Space M] [T3Space M] : Prop :=
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  (∀ {T : ℝ} {hT : 0 < T}
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel (S := S) (K := K)),
    PropProperEarlySeedLinearStatement (M := M) (S := S) K z) ∧
  PropProperEarlySeedLinearUniformStatement (M := M) ∧
  PropProperEarlySeedNonlinearStatement (M := M)

/-- The fixed scaled standard cutoff is eventually `standardCutoffProfile.scaled X 1`,
directly from the datum's `charts_cutoff_standard` field. -/
theorem ProperEarlySeedData.cutoff_eventually_eq_scaled
    {S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ} {z : TerminalKernel (S := S) (K := K)}
    (D : ProperEarlySeedData (M := M) (S := S) K z) {X : CylinderExponents}
    (hm : D.charts.m0 = (X.m : ℝ)) :
    ∀ᶠ s in atTop, D.charts.cutoff s = standardCutoffProfile.scaled X 1 s := by
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with s hs
  funext y
  rw [D.charts_cutoff_standard s hs y, hm]
  simp [ChartCutoffProfile.scaled, hs, Real.rpow_natCast]

/-- A chart family that agrees eventually with `D.charts.chart` and whose late tubes are
quotient embeddings is eventually tagged by the endpoint's `D.tangent`.  This is the
retagging obstruction: the quotient is determined by the tube embedding, not by a free
field. -/
theorem ProperEarlySeedData.quotient_eq_of_chart_eq
    {S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ} {z : TerminalKernel (S := S) (K := K)}
    (D : ProperEarlySeedData (M := M) (S := S) K z) {F : ℝ → Sec10CylChart M}
    (hfun : ∀ᶠ s in atTop, (F s).toFun = (D.charts.chart s).toFun)
    (hemb : ∀ᶠ s in atTop, Sec10QuotientTubeEmbedding (F s) (s ^ D.charts.m0)) :
    ∀ᶠ s in atTop, (F s).quotient = D.tangent := by
  filter_upwards [hfun, hemb, D.charts_embedding,
    Filter.eventually_gt_atTop (0 : ℝ)] with s hf he hde hs
  have hR : 0 < s ^ D.charts.m0 := Real.rpow_pos_of_pos hs _
  have hq := sec10QuotientTubeEmbedding_unique_quotient
    (C₁ := F s) (C₂ := D.charts.chart s) hR hf he hde
  rw [hq, D.charts_quotient s]

/-- Corollary `cor:initial-synchronous-observations` (`paper/generic-type-i.tex`, lines
14300--14467): along the early-seed schedule `S(γ) → ∞` for bounded initial perturbations
`‖v‖_{C⁰} ≤ B₀ γ`, synchronous scalar observations recover `𝓣(v)` and `Λ(v)` up to `o(γ)`.
The measurement is the linearized curvature integral built from the actual pullback
`K_h` and the fixed cutoff, not an arbitrary linear functional. -/
def CorInitialSynchronousObservationsLinearStatement
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel (S := S) (K := K))
    (ρ ψ : Sec10Cyl → ℝ) : Prop :=
  IsSolutionOn (I := I3) S →
    IsClosedRicciFlowHeatKernel (S := S) (K := K) →
    IsFastEndpoint (S := S) (K := K) z →
    ∀ (D : ProperEarlySeedData (M := M) (S := S) K z),
      IsScalarTestPair D.tangent ρ ψ →
      ∀ (B0 : ℝ), 0 < B0 →
        ∀ (sched : ℝ → ℝ), Tendsto sched (𝓝[>] (0 : ℝ)) atTop →
          (∃ (C β : ℝ), 0 < β ∧ 0 ≤ C ∧
            ∀ ε : ℝ, 0 < ε → ∀ᶠ γ in 𝓝[>] (0 : ℝ),
              ∃ θ : ℝ, |θ| ≤ C * Real.exp (-β * sched γ) ∧
                (∀ (v : InitialTensor M), c0NormAt D.g0 v ≤ ENNReal.ofReal (B0 * γ) →
                  ∀ (W : LinRicDeTurckSolution (S := S) v),
                    |Real.exp (-(sched γ)) *
                        (earlySeedScalarMeasure
                          (scaledChartMetric (D.charts.chart (sched γ))
                            (S.base.metric (T - Real.exp (-(sched γ)))) (sched γ))
                          ρ (D.charts.cutoff (sched γ)) (D.charts.cutoff_smooth (sched γ))
                          (W.pullbackField (D.charts.chart (sched γ)) (sched γ))) +
                        D.Tfun v| ≤ ε * γ ∧
                    |Real.exp (-(earlyLambda D.tangent) * (sched γ)) *
                        ((earlySeedScalarMeasure
                          (scaledChartMetric (D.charts.chart (sched γ))
                            (S.base.metric (T - Real.exp (-(sched γ)))) (sched γ))
                          ψ (D.charts.cutoff (sched γ)) (D.charts.cutoff_smooth (sched γ))
                          (W.pullbackField (D.charts.chart (sched γ)) (sched γ))) -
                          θ * (earlySeedScalarMeasure
                            (scaledChartMetric (D.charts.chart (sched γ))
                              (S.base.metric (T - Real.exp (-(sched γ)))) (sched γ))
                            ρ (D.charts.cutoff (sched γ)) (D.charts.cutoff_smooth (sched γ))
                            (W.pullbackField (D.charts.chart (sched γ)) (sched γ)))) -
                        D.Lfun v| ≤ ε * γ))

/-- The nonlinear part of `cor:initial-synchronous-observations`
(`paper/generic-type-i.tex:14300--14343, 14412--14420`), instantiated with any even axial
weight `ρ` (`IsEvenAxialWeight ρ`, e.g. `earlySeedStdRho`, `paper:14308`) and the exact
constructed normalized shape test `earlySeedStdPsi q` of `prop:proper-early-seed`
(`paper:14148--14159, 14309`).  It consumes **the same** upstairs BK comparison `comp` and
tensor shift `b` satisfying `SatisfiesEarlySeedNonlinearEstimates` from
`prop:proper-early-seed`, places `θ` inside the comparison-pair quantifier, includes the
supremum scalar curvature lower bound on `tsupport ρ ∪ tsupport (earlySeedStdPsi q)`, and
asserts existence and uniqueness of the exact scalar shift `|bhat| ≤ 1/4`. -/
def CorInitialSynchronousObservationsNonlinearStatement
    (M : Type u) [TopologicalSpace M] [ChartedSpace M3 M] [IsManifold I3 ∞ M]
    [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M] [T2Space M] [T3Space M] : Prop :=
  letI : IsManifold I3 1 M :=
    IsManifold.of_le (I := I3) (M := M) (n := (∞ : ℕ∞ω)) (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  ∃ (rfacMin pMin : ℕ → ℝ) (kMin : ℕ → ℕ),
    (∀ m0 : ℕ, 2 ≤ m0 → 1 < rfacMin m0 ∧ 2 < pMin m0 ∧ 4 ≤ kMin m0) ∧
    ∀ (gbg : SmoothRiemannianMetric I3 M) (q : Sec10CylinderQuotient)
      (Kfam : Set (Met I3 M)),
      IsCompact Kfam →
      (∀ g ∈ Kfam, (1 : ℝ≥0∞) ≤ maximalTime (I := I3) (M := M) g.toMetric) →
      ∀ (B0 : ℝ), 0 < B0 →
        ∀ (E : ℝ), 1 < E → earlySeedBKThreshold ≤ E →
          ∀ (a : ℝ), 0 < a → a < 1 / (E + 1 - earlyLambda q) →
            ∀ (sched : ℝ → ℝ),
              (∃ Cs : ℝ, ∀ γ : ℝ, γ ∈ Set.Ioo 0 1 →
                |sched γ - a * Real.log (1 / γ)| ≤ Cs) →
              ∀ (J rfac p0 c0 : ℝ) (m0 k0 : ℕ),
                0 < J → 2 ≤ m0 → rfacMin m0 ≤ rfac → pMin m0 ≤ p0 →
                  0 ≤ c0 → kMin m0 ≤ k0 →
                ∀ (ρ : Sec10Cyl → ℝ), IsEvenAxialWeight ρ →
                ∀ (Cb : ℝ) (Ck : ℕ → ℝ) (ωprop : ℝ → ℝ),
                  0 ≤ Cb → (∀ k : ℕ, 0 ≤ Ck k) →
                  (∀ r : ℝ, 0 ≤ ωprop r) → Tendsto ωprop (𝓝[>] (0 : ℝ)) (𝓝 0) →
                  ∃ (γ0 C β Cdiff : ℝ) (ωcor : ℝ → ℝ) (cSig γSig : ℝ → ℝ),
                    0 < γ0 ∧ 0 < β ∧ 0 ≤ C ∧ 0 ≤ Cdiff ∧
                    (∀ r : ℝ, 0 ≤ ωcor r) ∧ Tendsto ωcor (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
                    (∀ c0Sig : ℝ, 0 < c0Sig → 0 < cSig c0Sig ∧ 0 < γSig c0Sig) ∧
                    ∀ (γ : ℝ), γ ∈ Set.Ioo 0 γ0 →
                      ∀ (S : SolutionOn (I := I3) (M := M)
                          (RealTimeInterval.closedOpen 0 1 zero_lt_one))
                        (K : M → ℝ → M → ℝ → ℝ)
                        (z : TerminalKernel (S := S) (K := K))
                        (D : ProperEarlySeedData (M := M) (S := S) K z),
                        IsSolutionOn (I := I3) S →
                        maximalTime (I := I3) (M := M) (S.base.metric 0) = (1 : ℝ≥0∞) →
                        (⟨S.base.metric 0⟩ : Met I3 M) ∈ Kfam →
                        IsClosedRicciFlowHeatKernel (S := S) (K := K) →
                        IsFastEndpoint (S := S) (K := K) z →
                        HasUniformEarlySeedChartBounds D q J rfac (m0 : ℝ) p0 c0 k0 →
                        ∀ (S' : SolutionOn (I := I3) (M := M)
                            (RealTimeInterval.closedOpen 0 1 zero_lt_one)),
                          IsSolutionOn (I := I3) S' →
                          maximalTime (I := I3) (M := M) (S'.base.metric 0) = (1 : ℝ≥0∞) →
                          (⟨S'.base.metric 0⟩ : Met I3 M) ∈ Kfam →
                          let vDiff : InitialTensor M :=
                            metricAsTensor (S'.base.metric 0) -
                              metricAsTensor (S.base.metric 0)
                          c0NormAt gbg vDiff ≤ ENNReal.ofReal (B0 * γ) →
                          ∀ (comp : EarlySeedBKComparison (M := M) S K z D S' J rfac (sched γ))
                            (b : ℝ),
                            SatisfiesEarlySeedNonlinearEstimates D q E J rfac (sched γ) γ
                              Cb (ωprop γ) Ck (earlySeedStdPsi q) comp b →
                              (∃ θ : ℝ,
                                |θ| ≤ C * Real.exp (-β * sched γ) ∧
                                |Real.exp (-(sched γ)) *
                                    earlySeedActualScalarMeasure
                                      (comp.G (sched γ)) ρ
                                      (earlySeedShiftedMetric D (sched γ) 0) +
                                  D.Tfun vDiff| ≤ ωcor γ * γ ∧
                                |Real.exp (-(earlyLambda q) * sched γ) *
                                    (earlySeedActualScalarMeasure
                                        (comp.G (sched γ)) (earlySeedStdPsi q)
                                        (earlySeedShiftedMetric D (sched γ) 0) -
                                      θ * earlySeedActualScalarMeasure
                                        (comp.G (sched γ)) ρ
                                        (earlySeedShiftedMetric D (sched γ) 0)) -
                                  D.Lfun vDiff| ≤ ωcor γ * γ) ∧
                              (∀ c0Sig : ℝ, 0 < c0Sig → γ < γSig c0Sig →
                                c0Sig * γ ≤ |D.Tfun vDiff| + |D.Lfun vDiff| →
                                ENNReal.ofReal
                                    (cSig c0Sig * γ * Real.exp (earlyLambda q * sched γ)) ≤
                                  ⨆ y ∈ (tsupport ρ ∪ tsupport (earlySeedStdPsi q)),
                                    ENNReal.ofReal
                                      |metricScalarAt (I := Sec10CylModel) (M := Sec10Cyl)
                                          (comp.G (sched γ)) y -
                                        metricScalarAt (I := Sec10CylModel) (M := Sec10Cyl)
                                          (earlySeedShiftedMetric D (sched γ) 0) y|) ∧
                              (∃ bhat : ℝ,
                                |bhat| ≤ 1 / 4 ∧
                                earlySeedScalarShiftEquation
                                  (comp.G (sched γ)) ρ
                                  (earlySeedShiftedMetric D (sched γ) bhat) ∧
                                (∀ bhat' : ℝ, |bhat'| ≤ 1 / 4 →
                                  earlySeedScalarShiftEquation
                                    (comp.G (sched γ)) ρ
                                    (earlySeedShiftedMetric D (sched γ) bhat') →
                                  bhat' = bhat) ∧
                                |bhat - b| ≤
                                  Cdiff * γ * Real.exp (earlyLambda q * sched γ) ∧
                                |Real.exp (-(sched γ)) * bhat - D.Tfun vDiff| ≤
                                  ωcor γ * γ ∧
                                |Real.exp (-(earlyLambda q) * sched γ) *
                                    earlySeedActualScalarMeasure
                                      (comp.G (sched γ)) (earlySeedStdPsi q)
                                      (earlySeedShiftedMetric D (sched γ) bhat) -
                                  D.Lfun vDiff| ≤ ωcor γ * γ)

/-- The full corollary `cor:initial-synchronous-observations`: its linear coefficient
statement for every fast cylindrical endpoint together with the uniform nonlinear two-flow
scalar measurements, support supremum lower bound, and exact scalar time shift tied to the
same BK comparison as `prop:proper-early-seed`. -/
def CorInitialSynchronousObservationsStatement
    (M : Type u) [TopologicalSpace M] [ChartedSpace M3 M] [IsManifold I3 ∞ M]
    [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M] [T2Space M] [T3Space M] : Prop :=
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  (∀ {T : ℝ} {hT : 0 < T}
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel (S := S) (K := K))
    (ρ ψ : Sec10Cyl → ℝ),
    CorInitialSynchronousObservationsLinearStatement (M := M) (S := S) K z ρ ψ) ∧
  CorInitialSynchronousObservationsNonlinearStatement (M := M)

/-! ## Fast-response charts (`lem:fast-response-charts`) -/

/-- A chart family with the growing-tube accuracy, central alignment and chart-velocity
error of `paper:14469--14475`.  The velocity is the material velocity of the chart. -/
structure EarlySeedChartFamily (S : SolutionOn (I := I3) (M := M)
    (RealTimeInterval.closedOpen 0 T hT)) (K : M → ℝ → M → ℝ → ℝ)
    (z : TerminalKernel (S := S) (K := K)) extends EarlySeedCharts (S := S) where
  velocity : ℝ → (y : Sec10Cyl) → TangentSpace Sec10CylModel y
  velocity_material : IsMaterialVelocity (fun s y => (chart s).toFun y) velocity
  velocity_bound : ∀ᶠ s in atTop, ∀ y ∈ tube (s ^ m0),
    ‖velocity s y - modelVelocity y‖ ≤ c0 * s ^ (-p0)
  central : ∀ᶠ s in atTop, ∀ p : M,
    Sec10IsH3CenterAt (S := S) (K := K) z (T - Real.exp (-s)) p →
      ∃ y : Sec10Cyl, y.2 = 0 ∧
        riemannianEDistOf (I := I3) (rescaledFlowMetric (S := S) s) p
          ((chart s).toFun y) ≤ ENNReal.ofReal c0

/-- Two charts of the same terminal kernel, with the velocity and central-section data of
`lem:fast-response-charts`. -/
structure TwoEarlySeedCharts (S : SolutionOn (I := I3) (M := M)
    (RealTimeInterval.closedOpen 0 T hT)) (K : M → ℝ → M → ℝ → ℝ)
    (z : TerminalKernel (S := S) (K := K)) where
  C1 : EarlySeedChartFamily (S := S) (K := K) (z := z)
  C2 : EarlySeedChartFamily (S := S) (K := K) (z := z)

/-- A model isometry `(p,x) ↦ (O p, ε x)` of the round cylinder, with `O` a smooth
bijective metric isometry of `S²_{√2}` (the `O(3)` part) and `ε = ±1`. -/
structure ModelCylinderIsometry where
  rotation : SpatialNeckSphere → SpatialNeckSphere
  rotation_smooth : ContMDiff (𝓡 2) (𝓡 2) ∞ rotation
  rotation_bijective : Function.Bijective rotation
  rotation_isometry : ∀ (p : SpatialNeckSphere) (v w : TangentSpace (𝓡 2) p),
    (DifferentialGeometry.Geometry.roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner
      (rotation p) (mfderiv (𝓡 2) (𝓡 2) rotation p v) (mfderiv (𝓡 2) (𝓡 2) rotation p w) =
      (DifferentialGeometry.Geometry.roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner
        p v w
  axialSign : ℝ
  axialSign_mem : axialSign = 1 ∨ axialSign = -1

namespace ModelCylinderIsometry

/-- The action `(p,x) ↦ (O p, ε x)` on the model cylinder. -/
def toFun (Φ : ModelCylinderIsometry) (y : Sec10Cyl) : Sec10Cyl :=
  (Φ.rotation y.1, Φ.axialSign * y.2)

end ModelCylinderIsometry

/-- The transition `F_{2,s}^{-1} F_{1,s}` between two charts converges in `C¹` on every
compact slab, after choosing a lift, to the model isometry `Φ` (`paper:14489--14506`). -/
def ChartTransitionConverges {S : SolutionOn (I := I3) (M := M)
    (RealTimeInterval.closedOpen 0 T hT)} {K : M → ℝ → M → ℝ → ℝ}
    {z : TerminalKernel (S := S) (K := K)}
    (C1 C2 : EarlySeedChartFamily (S := S) (K := K) (z := z))
    (Φ : ModelCylinderIsometry) : Prop :=
  ∀ R : ℝ, 0 < R →
    ∃ T : ℝ → Sec10Cyl → Sec10Cyl,
      (∀ᶠ s in atTop, ∀ y ∈ tube R,
        (C2.chart s).toFun (T s y) = (C1.chart s).toFun y) ∧
      TendstoUniformlyOn (fun s y => T s y) Φ.toFun atTop (tube R) ∧
      ∀ y ∈ tube R,
        Tendsto (fun s => mfderiv Sec10CylModel Sec10CylModel (T s) y) atTop
          (𝓝 (mfderiv Sec10CylModel Sec10CylModel Φ.toFun y))

/-- The coefficient limits of a chart, with the response functionals it defines. -/
structure ChartLimits {S : SolutionOn (I := I3) (M := M)
    (RealTimeInterval.closedOpen 0 T hT)} (q : Sec10CylinderQuotient)
    (C : EarlySeedCharts (S := S)) where
  Tfun : InitialTensor M → ℝ
  Lfun : InitialTensor M → ℝ
  cfun : InitialTensor M → ℝ
  time_tendsto : ∀ {v : InitialTensor M} (W : LinRicDeTurckSolution (S := S) v),
    Tendsto (fun s => Real.exp (-s) * earlySeedTimeCoeff (S := S) C W s) atTop
      (𝓝 (Tfun v))
  shape_tendsto : ∀ {v : InitialTensor M} (W : LinRicDeTurckSolution (S := S) v),
    Tendsto (fun s => Real.exp (-(earlyLambda q) * s) *
      earlySeedShapeCoeff (S := S) q C W s) atTop (𝓝 (Lfun v))
  dx2_tendsto : q = .reflected →
    ∀ {v : InitialTensor M} (W : LinRicDeTurckSolution (S := S) v),
      Tendsto (fun s => Real.exp (-(earlyLambda q) * s) *
        earlySeedDx2Coeff (S := S) C W s) atTop (𝓝 (cfun v))

/-- The scalar coefficient `c_sc` of `prop:quotient-scalar-rate` in a chart: the limit
`e^{νs}(R(Q_s)-1) → c_sc P_q(x)`, with `ν = 1` on the reflected quotient and `ν = 1/2`
otherwise (`paper:14484--14488`). -/
def QuotientScalarCoefficient {S : SolutionOn (I := I3) (M := M)
    (RealTimeInterval.closedOpen 0 T hT)} (C : EarlySeedCharts (S := S))
    (q : Sec10CylinderQuotient) (c : ℝ) : Prop :=
  let ν : ℝ := if q = .reflected then 1 else 1 / 2
  ∀ y : Sec10Cyl, scalarProfile q y.2 ≠ 0 →
    Tendsto (fun s => Real.exp (ν * s) *
      (metricScalarAt (I := Sec10CylModel) (M := Sec10Cyl)
        (scaledChartMetric (C.chart s)
          (S.base.metric (T - Real.exp (-s))) s) y - 1)) atTop
      (𝓝 (c * scalarProfile q y.2))

/-- A cutoff of the prescribed kind. -/
structure EarlySeedCutoff (m0 : ℝ) where
  cutoff : ℝ → Sec10Cyl → ℝ
  cutoff_smooth : ∀ s, ContMDiff Sec10CylModel 𝓘(ℝ, ℝ) ∞ (cutoff s)
  cutoff_axial : ∀ s y z, y.2 = z.2 → cutoff s y = cutoff s z
  cutoff_even : ∀ s y, cutoff s (y.1, -y.2) = cutoff s y
  cutoff_support : ∀ s : ℝ, 0 < s → ∀ y, cutoff s y ≠ 0 → |y.2| < s ^ m0
  cutoff_eq_one : ∀ s : ℝ, 0 < s → ∀ y, |y.2| ≤ (1 / 2) * s ^ m0 → cutoff s y = 1

/-- Explicit scaled cutoff built from `standardCutoffProfile` on positive rescaled time
`0 < s`, extended by `0` for `s ≤ 0` (`paper/generic-type-i.tex:13191--13195`). -/
def earlySeedStandardCutoff (m0 : ℝ) : EarlySeedCutoff m0 where
  cutoff := fun s y => if 0 < s then standardCutoffProfile.fn (y.2 / s ^ m0) else 0
  cutoff_smooth s := by
    by_cases hs : 0 < s
    · have hfun : (fun y : Sec10Cyl =>
          if 0 < s then standardCutoffProfile.fn (y.2 / s ^ m0) else 0) =
          fun y : Sec10Cyl => standardCutoffProfile.fn (y.2 / s ^ m0) := by
        funext y
        simp [hs]
      rw [hfun]
      have hsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
          (fun t : ℝ => standardCutoffProfile.fn (t / s ^ m0)) :=
        standardCutoffProfile.smooth.contMDiff.comp (contDiff_id.div_const (s ^ m0)).contMDiff
      exact hsm.comp (contMDiff_snd (I := 𝓡 2) (J := 𝓘(ℝ, ℝ)) (n := ∞))
    · have hfun : (fun y : Sec10Cyl =>
          if 0 < s then standardCutoffProfile.fn (y.2 / s ^ m0) else 0) =
          fun _ : Sec10Cyl => (0 : ℝ) := by
        funext y
        simp [hs]
      rw [hfun]
      exact contMDiff_const
  cutoff_axial s y z hyz := by simp [hyz]
  cutoff_even s y := by
    by_cases hs : 0 < s <;> simp [hs, neg_div, standardCutoffProfile.even]
  cutoff_support s hs y hne := by
    simp only [hs, ite_true] at hne
    have hlt : |y.2 / s ^ m0| < 1 := standardCutoffProfile.support_in _ hne
    have hpos : 0 < s ^ m0 := Real.rpow_pos_of_pos hs m0
    rwa [abs_div, abs_of_pos hpos, div_lt_one hpos] at hlt
  cutoff_eq_one s hs y hle := by
    simp only [hs, ite_true]
    apply standardCutoffProfile.eq_one_on
    have hpos : 0 < s ^ m0 := Real.rpow_pos_of_pos hs m0
    rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    linarith

/-- Non-vacuity of `EarlySeedCutoff m0` for any `m0 : ℝ`. -/
theorem nonempty_earlySeedCutoff (m0 : ℝ) : Nonempty (EarlySeedCutoff m0) :=
  ⟨earlySeedStandardCutoff m0⟩

/-- On positive rescaled times `s > 0`, `earlySeedStandardCutoff (X.m : ℝ)` agrees identically
with `standardCutoffProfile.scaled X 1 s`. -/
theorem earlySeedStandardCutoff_eq_profileCutoff_of_pos (X : CylinderExponents)
    {s : ℝ} (hs : 0 < s) :
    (earlySeedStandardCutoff (X.m : ℝ)).cutoff s = standardCutoffProfile.scaled X 1 s := by
  funext y
  simp [earlySeedStandardCutoff, ChartCutoffProfile.scaled, hs, Real.rpow_natCast]

/-- Eventual agreement of `earlySeedStandardCutoff (X.m : ℝ)` with
`standardCutoffProfile.scaled X 1` along `atTop`. -/
theorem earlySeedStandardCutoff_eventually_eq_profileCutoff (X : CylinderExponents) :
    ∀ᶠ s in atTop,
      (earlySeedStandardCutoff (X.m : ℝ)).cutoff s = standardCutoffProfile.scaled X 1 s := by
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with s hs
  exact earlySeedStandardCutoff_eq_profileCutoff_of_pos X hs

/-- Lemma `lem:fast-response-charts` (`paper/generic-type-i.tex`, lines 14469--14562).

Two charts with the accuracy, central alignment and velocity bounds of the early-seed
construction have a transition that converges in `C¹` on every compact slab to a model
isometry `(p,x) ↦ (Op, εx)`.  The clock functional `T` is the same in both charts; the
shape functional `Λ` changes by `ε` on a signed axis and is unchanged on a reflected
axis; the reflected `dx²` coefficient `c` is unchanged; any two admissible cutoffs give
the same coefficients in a fixed chart; and the scalar coefficient `c_sc` changes by
`ε` on a signed cylinder and is invariant under reflection. -/
def LemFastResponseChartsStatement : Prop :=
  ∀ (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel (S := S) (K := K)),
    Sec10HasCylindricalTangent (S := S) (K := K) z →
      ∀ (D : ProperEarlySeedData (M := M) (S := S) K z)
        (Two : TwoEarlySeedCharts (S := S) (K := K) z),
        (∀ s, (Two.C1.chart s).quotient = D.tangent) →
        (∀ s, (Two.C2.chart s).quotient = D.tangent) →
        ∀ (L1 : ChartLimits (S := S) D.tangent Two.C1.toEarlySeedCharts)
          (L2 : ChartLimits (S := S) D.tangent Two.C2.toEarlySeedCharts),
        ∃ Φ : ModelCylinderIsometry,
          ChartTransitionConverges Two.C1 Two.C2 Φ ∧
          (∀ v : InitialTensor M, L1.Tfun v = L2.Tfun v) ∧
          ((D.tangent : Sec10CylinderQuotient) = .reflected →
            ∀ v : InitialTensor M, L2.Lfun v = L1.Lfun v) ∧
          ((D.tangent : Sec10CylinderQuotient) ≠ .reflected →
            ∀ v : InitialTensor M, L2.Lfun v = Φ.axialSign * L1.Lfun v) ∧
          ((D.tangent : Sec10CylinderQuotient) = .reflected →
            ∀ v : InitialTensor M, L2.cfun v = L1.cfun v) ∧
          (∀ (χ : EarlySeedCutoff Two.C1.m0),
            ∀ {v : InitialTensor M} (W : LinRicDeTurckSolution (S := S) v),
              Tendsto (fun s => Real.exp (-s) *
                (earlySeedTimeCoeffWith (S := S) Two.C1.toEarlySeedCharts χ.cutoff W s -
                  earlySeedTimeCoeff (S := S) Two.C1.toEarlySeedCharts W s)) atTop (𝓝 0)) ∧
          (∀ (χ : EarlySeedCutoff Two.C1.m0),
            ∀ {v : InitialTensor M} (W : LinRicDeTurckSolution (S := S) v),
              Tendsto (fun s => Real.exp (-(earlyLambda D.tangent) * s) *
                (earlySeedShapeCoeffWith (S := S) D.tangent Two.C1.toEarlySeedCharts
                    χ.cutoff W s -
                  earlySeedShapeCoeff (S := S) D.tangent Two.C1.toEarlySeedCharts W s))
                atTop (𝓝 0)) ∧
          ((D.tangent : Sec10CylinderQuotient) = .reflected →
            ∀ (χ : EarlySeedCutoff Two.C1.m0),
              ∀ {v : InitialTensor M} (W : LinRicDeTurckSolution (S := S) v),
                Tendsto (fun s => Real.exp (-(earlyLambda D.tangent) * s) *
                  (earlySeedDx2CoeffWith (S := S) Two.C1.toEarlySeedCharts χ.cutoff W s -
                    earlySeedDx2Coeff (S := S) Two.C1.toEarlySeedCharts W s))
                  atTop (𝓝 0)) ∧
          (∀ (c1 c2 : ℝ),
            QuotientScalarCoefficient (S := S) Two.C1.toEarlySeedCharts D.tangent c1 →
            QuotientScalarCoefficient (S := S) Two.C2.toEarlySeedCharts D.tangent c2 →
            ((D.tangent : Sec10CylinderQuotient) = .reflected → c2 = c1) ∧
            ((D.tangent : Sec10CylinderQuotient) ≠ .reflected → c2 = Φ.axialSign * c1))

end GenericTypeI
