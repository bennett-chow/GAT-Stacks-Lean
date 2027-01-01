/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevCaptureHitBandProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevAlongPotentialEquicont
import RicciFlow.Bamler.Structure.ClosedUnitSourceRegularPole
import RicciFlow.Bamler.Entropy.Signs

/-! # Child (E) of the band over the splitting-map child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.5748 (`eq_def_q_i_codim_2`) and
l.7292–7294; Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence`
(Theorem 9.31(a), (c)).

`weakBckwdsDevAlongRadialEquicont_of_splitSq` proves the frozen
`WeakBckwdsDevAlongRadialEquicontStatement` (`WeakBckwdsDevCaptureHitBandProof.lean`) over one
named open child:

* **(E-y), open** `WeakBckwdsDevAlongSplitSqEquicontStatement`: at `y₀ ∈ ℛ*` with
  `t(y₀) ∈ [-2, -1]`, the squared norms `|yₘ|²` of the row splitting maps read along `Dg.map m`
  are eventually `δ`-close to their value at `y₀` on a neighbourhood of `y₀` in `ℛ*`.

Proved here and in `WeakBckwdsDevAlongPotentialEquicont.lean`, with no children:

* (E-f) the potential part: the row potential `fₘ` and the term `4(T - s)(fₘ - Wₘ)` of the radial
  function (`LimitRowSpacetimeMapsAlong'.potential_equicont`), with the entropy bound
  `|Wₘ| ≤ |Y|` (`WeakBckwdsRowHyps.limitRow_lrW_abs_le`: `-Y ≤ Wₘ` is hypothesis (i), and
  `Wₘ ≤ 0` is `pointedNashEntropy_nonpos` on the regular kernel slab);
* the assembly: `qₘ = 4(T - s)(fₘ - Wₘ) - |yₘ|²`, so the two halves give `δ`.

No `Thm214Nash`, `hBoot`, `Box210` nullity, all-`φ` or all-`Δ` hypothesis is a binder of any
statement here; neither `ℛ = ℛ*`, `SurvivalFloorExit`, the static-limit times clause, an endpoint
radius floor nor worldline persistence is assumed.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The entropy bound of the rows -/

/-- **The row entropies are bounded**: `-Y ≤ 𝒩_{p,T}(1) ≤ 0` on a limit row of rows satisfying
(i)–(v), the upper bound by `pointedNashEntropy_nonpos` on the regular kernel slab. -/
theorem WeakBckwdsRowHyps.limitRow_lrW_abs_le [NeZero (Module.finrank ℝ E)] {n : ℕ} {Y : ℝ}
    {X : ℕ → ClosedUnitRicciSource.{u} E} {D ε : ℕ → ℝ}
    {y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ} {U : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    {ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M}
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ) (hD : ∀ i, 1 < D i) (i : ℕ) :
    |lrW (h.limitRow hD i)| ≤ |Y| := by
  have hlow : -Y ≤ lrW (h.limitRow hD i) := (h.limitRow hD i).entropy
  have hup : lrW (h.limitRow hD i) ≤ 0 := by
    have h1 := h.one_lt_slab hD i
    have haT : (X i).kernelStart < (X i).time := by linarith
    have hJ := h.regular i
    have hK : IsEvolvingHeatKernel (X i).data.S.base.metric (X i).kernelStart (X i).time
        ((X i).atRegularPole _ _ haT hJ).kernel := ((X i).atRegularPole _ _ haT hJ).isKernel
    have hg := (X i).data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
    have hflow : Ioo (X i).kernelStart (X i).time ⊆ (X i).domain.regular :=
      Ioo_subset_Icc_self.trans hJ
    have hcar : Icc (X i).kernelStart (X i).time ⊆ (X i).domain.carrier :=
      hJ.trans (X i).domain.regular_subset
    have hτ : (1 : ℝ) ∈ Ioc 0 ((X i).time - (X i).kernelStart) := ⟨one_pos, h1.le⟩
    have hnp := pointedNashEntropy_nonpos (X i).data.S (X i).data.isSolution hK hg le_rfl hflow
      hcar hτ (X i).data.basepoint
    have heq : pointedNashEntropy (X i).data.S.base.metric ((X i).atRegularPole _ _ haT hJ).kernel
          ((X i).time - 1) (X i).time (X i).data.basepoint =
        pointedNashEntropy (X i).data.S.base.metric (X i).kernel ((X i).time - 1) (X i).time
          (X i).data.basepoint :=
      pointedNashEntropy_eq_of_kernel_row_eq _ fun z =>
        (X i).atRegularPole_kernel_eq _ _ haT hJ le_rfl le_rfl (by linarith) (by linarith) le_rfl
          (X i).data.basepoint z
    simp only [SolutionOn.family] at hnp
    rw [heq] at hnp
    exact hnp
  rw [abs_le]
  constructor
  · linarith [le_abs_self Y]
  · linarith [abs_nonneg Y]

/-! ## Child (E-y) -/

variable (E) in
/-- **Child (E-y): equicontinuity of the squared splitting maps along the glued maps** (Bamler
II Theorem 9.31(a), (c); Bamler III l.5748 and the convergence of the splitting maps on `ℛ` used
at l.7186–7199). In the setting of `WeakBckwdsDevAlongRadialEquicontStatement`, at `y₀ ∈ ℛ*` with
`t(y₀) ∈ [-2, -1]` and for `δ > 0` there is a neighbourhood `O` of `y₀` such that, eventually in
`m`, at every `y₁ ∈ O ∩ ℛ*` the squared norm `Σⱼ yⱼ²` of the row splitting map at time `t(y₁)`
read along `Dg.map m` is within `δ` of its value at `y₀`.

*Why true.* Take a compact neighbourhood `Q ⊆ ℛ*` of `y₀`. The splitting maps solve the heat
equation on `[T - D, T]` with `D → ∞` (`heat`), have mean `0` against `ν_{p,T;s}` at every time
(`IsStrongSplittingMap.mean`) and `∫ |∇yⱼ|² dν_s ≤ C` at times `s ∈ [T - 3, T]` (`gram` and the
monotonicity of `s ↦ ∫ |∇yⱼ|² dν_s`), so by the Poincaré inequality for `ν_{p,T;s}` (Bamler I,
Thm 1.10) `∫ yⱼ² dν_s ≤ 2|s - T| C`.
On `Dg.map m (Q)` the curvature radius and the conjugate density are bounded below uniformly in
`m` (`radius_lower`, `density_lower`), so the `L²(dν)` bound is a local `L²` bound on parabolic
cylinders of a fixed size, and local parabolic estimates bound `|∇yⱼ|` and `|∂ₜ yⱼ| = |Δyⱼ|`
there uniformly in `m`. With `joint_metric` and `time_vector` (the maps are uniformly bi-Lipschitz
in space-time on `Q`), `Σⱼ yⱼ² ∘ Dg.map m` is equicontinuous at `y₀`.

*Refute notes.* (1) Without the mean normalization, `yⱼ + cₘ` with `cₘ → ∞` would break the
squared version, but `mean` fixes the constant at every time. (2) The Hessian bound is only in
`L²`, so equicontinuity cannot come from the splitting estimates alone; it comes from interior
parabolic regularity, which needs the two floors above, available only on `ℛ*` — hence only
points of `ℛ*` are read. (3) Static flat rows `ℝ² × ℝ^{n-2}` (tori of growing size) with
identity maps: `yⱼ` are coordinates, fixed smooth functions; the statement holds. No
counterexample found. -/
def WeakBckwdsDevAlongSplitSqEquicontStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t,
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) φ R C → ∀ M : ℕ,
    (∀ k, (weakBckwdsDevSlabRows h L hξ hD (φ (k + M))).shiftStart < -3) →
    Setting (limitRowWindow (weakBckwdsDevSlabRows h L hξ hD) φ R M (-3))
      (limitRowWindowCorrespondence (weakBckwdsDevSlabRows h L hξ hD) φ R C M (-3))
      (∅ ∩ Ioo (-3) 0) (bamlerHn (Module.finrank ℝ E)) →
    ∀ (hI : ∀ o, (limitRowWindow (weakBckwdsDevSlabRows h L hξ hD) φ R M (-3) o).times.OrdConnected)
      (hIn : ∀ o, (limitRowWindow (weakBckwdsDevSlabRows h L hξ hD) φ R M (-3) o).times.Nontrivial)
      (hcompat : RegularPartsCompatible
        (limitRowWindow (weakBckwdsDevSlabRows h L hξ hD) φ R M (-3)))
      (Dg : LimitRowSpacetimeMapsAlong'' (weakBckwdsDevSlabRows h L hξ hD) φ R C M (-3) hI hIn
        hcompat id),
    ∀ y₀ ∈ limitRowStar (weakBckwdsDevSlabRows h L hξ hD) φ R C M (-3) hI hIn hcompat,
      (y₀.time : ℝ) ∈ Icc (-2 : ℝ) (-1) → ∀ δ : ℝ, 0 < δ →
      ∃ O ∈ 𝓝 y₀, ∀ᶠ m in atTop, ∀ y₁ ∈ O,
        y₁ ∈ limitRowStar (weakBckwdsDevSlabRows h L hξ hD) φ R C M (-3) hI hIn hcompat →
        |∑ j, y (L.subsequence (ξ (φ m))) j
              ((weakBckwdsDevSlabRows h L hξ hD (φ m)).T + (y₁.time : ℝ)) (Dg.map m y₁) ^ 2 -
          ∑ j, y (L.subsequence (ξ (φ m))) j
              ((weakBckwdsDevSlabRows h L hξ hD (φ m)).T + (y₀.time : ℝ)) (Dg.map m y₀) ^ 2| < δ

/-! ## The assembly -/

/-- Two halves of a difference of differences. -/
theorem abs_sub_sub_sub_lt_of_halves {A₀ A₁ S₀ S₁ δ : ℝ} (hA : |A₁ - A₀| < δ / 2)
    (hS : |S₁ - S₀| < δ / 2) : |(A₁ - S₁) - (A₀ - S₀)| < δ := by
  rw [abs_lt] at hA hS ⊢
  constructor <;> linarith [hA.1, hA.2, hS.1, hS.2]

/-- **Child (E) over child (E-y).** The radial function is `4(T - s)(f - W) - |y|²`; the first
term is equicontinuous by `LimitRowSpacetimeMapsAlong'.potential_equicont` with `|W| ≤ |Y|`,
the second by child (E-y). -/
theorem weakBckwdsDevAlongRadialEquicont_of_splitSq
    (hY : WeakBckwdsDevAlongSplitSqEquicontStatement.{u} E) :
    WeakBckwdsDevAlongRadialEquicontStatement.{u} E := by
  intro _ n hn hn2 Y X D ε y U ψ h t ht L ξ hξ hD φ R C hZ M hlt hS hI hIn hcompat Dg y₀ hy₀
    ht₀ δ hδ
  obtain ⟨O₁, hO₁, hev₁⟩ := hY n hn hn2 Y X D ε y U ψ h t ht L ξ hξ hD φ R C hZ M hlt hS hI hIn
    hcompat Dg y₀ hy₀ ht₀ (δ / 2) (half_pos hδ)
  have hh := h.comp (L.strictMono.comp hξ).tendsto_atTop
  obtain ⟨O₂, hO₂, hev₂⟩ := Dg.toLimitRowSpacetimeMapsAlong'.potential_equicont
    (hh.limitRow_tolerance_tendsto hD) hZ hlt hS (B₀ := |Y|)
    (fun m => hh.limitRow_lrW_abs_le hD _) hy₀ ht₀ (half_pos hδ)
  refine ⟨O₁ ∩ O₂, inter_mem hO₁ hO₂, ?_⟩
  filter_upwards [hev₁, hev₂] with m h1 h2 y₁ hy₁ hy₁S
  obtain ⟨hq, hf⟩ := h2 y₁ hy₁.2 hy₁S
  have hs := h1 y₁ hy₁.1 hy₁S
  refine ⟨?_, lt_of_lt_of_le hf (half_le_self hδ.le)⟩
  unfold LimitRow.radial
  exact abs_sub_sub_sub_lt_of_halves hq hs

/-- **The band child with child (H) proved and child (E) over child (E-y).** -/
theorem weakBckwdsDevCaptureHitBand_of_splitSq
    (hY : WeakBckwdsDevAlongSplitSqEquicontStatement.{u} E) :
    WeakBckwdsDevCaptureHitBandStatement.{u} E :=
  weakBckwdsDevCaptureHitBand_of_equicont (weakBckwdsDevAlongRadialEquicont_of_splitSq hY)

end RicciFlow.Bamler.Structure
