/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoConeSameChartsRadialProof
import RicciFlow.Bamler.Structure.CodimTwoConeSameChartsCoreSubseq

/-! **OFF-ROUTE for Prop 16.1 (Lane C, 2026-11-30).** The same-chart transfers (Coord, Radial,
Metric, Exhaustion), their fills and `CodimTwoRegularChartStaticExtendUniformStatementGen` are
not on the Prop 16.1 route: `hConeLimG` is proved at a single age
(`codimTwoConeSliceLimitGen`, `Prop161Proved.lean`, via `codimTwoConeSliceLimitGen_of_singleAge`),
which needs no every-age family and no age propagation. Kept for reference; not deleted. -/

/-! # The radial drift child from the coordinate transfer and the potential drift

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Prop_eps_reg_codim_2`
(lines 5915–5935); Bamler II, Theorems 9.31 and 9.58.

The radial function is `qᵢ = Pᵢ - Σⱼ (yʲᵢ)²` with the scaled potential
`Pᵢ(t) = 4(Tᵢ - t)(fᵢ(t) - Wᵢ)` (`CodimTwoBadRowGen.scaledPotential`). Given the coordinate
transfer child (the coordinates at age `a` read through the age-`a₀` charts converge to
`z.2 j`, as at age `a₀`), the radial drift reduces to the **scaled-potential drift**
`Pᵢ(Tᵢ - a) - Pᵢ(Tᵢ - a₀) → 0` read through the charts
(`CodimTwoConeSameChartsPotentialDriftStatementGen`). On the static self-similar cone limit
`P∞ = s² + |y|²` at every age, which is why it is true.

* `codimTwoConeSameChartsRadialDrift_of_children` (headline);
* `codimTwoConeSameChartsRadialTransfer_of_children`: the frozen radial transfer child over the
  coordinate transfer child and the potential drift child.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The scaled potential `Pᵢ(t) = 4(Tᵢ - t)(fᵢ(t) - Wᵢ)`. -/
def CodimTwoBadRowGen.scaledPotential {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y)
    (t : ℝ) (x : X.M) : ℝ :=
  4 * (X.T - t) * (X.potential t x - X.unitEntropy)

theorem CodimTwoBadRowGen.scaledPotential_eq {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y)
    (y : Fin (codimTwoSplitDim n) → ℝ → X.M → ℝ) (t : ℝ) (x : X.M) :
    X.scaledPotential t x = X.radial y t x + ∑ j, y j t x ^ 2 := by
  unfold CodimTwoBadRowGen.scaledPotential CodimTwoBadRowGen.radial
  ring

variable (E) in
/-- **Child (scaled-potential drift; lines 5915–5935, Paper II Theorems 9.31 and 9.58).**
Under the hypotheses of `CodimTwoConeSameChartsRadialDriftStatementGen`, along a further
subsequence `ν ∘ μ` the scaled potentials `Pᵢ = 4τ(fᵢ - Wᵢ)` at ages `a` and `a₀`, read
through the **same** age-`a₀` charts, differ by `o(1)` in `C^∞` on compacta of `{s > 0}`.

Why true: the chart images lie in `D.map` of compacta of `ℛ*` whose `∂_t`-orbits between `-a₀`
and `-a` stay in `ℛ*`; there `fᵢ ∘ D.map` converges smoothly (`D.density_joint`), and on the
static self-similar cone limit `f∞ = W∞ + (s² + |y∞|²)/(4τ)`, so `4τ(f∞ - W∞) = s² + |y∞|²` is
constant along the `∂_t`-orbits; `Wᵢ → W∞` is common to both ages. Unlike the radial drift it
does not involve the coordinates `yⁱ`. -/
def CodimTwoConeSameChartsPotentialDriftStatementGen (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y)
    (y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ) (δ : ℕ → ℝ),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) → Tendsto δ atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) →
    (∀ᶠ i in atTop, IsAlmostStatic (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    (∀ᶠ i in atTop, IsAlmostSelfsimilar (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))),
      IsBadRowSlabLimit X φ R C →
      ∀ s : ℕ → ℕ, StrictMono s → ∀ (Link : Type) [Fintype Link], ∀ a₀ ∈ Ioo (1 : ℝ) 2,
        ∀ G₀ : CodimTwoConeRadialAgeChartsGen X y (fun i => φ (s i)) Link a₀,
        ∀ a ∈ Ioo (1 : ℝ) 2,
          ∀ b : Link,
          ∀ w : ℝ, w < -2 → ∀ M : ℕ, (∀ k, (X (φ (k + M))).toLimitRow.shiftStart < w) →
          Setting (limitRowWindow (fun i => (X i).toLimitRow) φ R M w)
            (limitRowWindowCorrespondence (fun i => (X i).toLimitRow) φ R C M w)
            (∅ ∩ Ioo w 0) (bamlerHn (Module.finrank ℝ E)) →
          ∀ (hI : ∀ o, (limitRowWindow (fun i => (X i).toLimitRow) φ R M w o).times.OrdConnected)
            (hIn : ∀ o, (limitRowWindow (fun i => (X i).toLimitRow) φ R M w o).times.Nontrivial)
            (hcompat : RegularPartsCompatible
              (limitRowWindow (fun i => (X i).toLimitRow) φ R M w)),
          ∀ ν : ℕ → ℕ, StrictMono ν →
          LimitRowSpacetimeMapsAlong' (fun i => (X i).toLimitRow) φ R C M w hI hIn hcompat
            (s ∘ ν) →
          ∃ μ : ℕ → ℕ, StrictMono μ ∧
            MapCInfConvergenceOnCompacts {z | 0 < z.1}
              (fun k z => (X (φ (s (ν (μ k))))).scaledPotential
                  ((X (φ (s (ν (μ k))))).T - a) (G₀.chart (ν (μ k)) b z) -
                (X (φ (s (ν (μ k))))).scaledPotential
                  ((X (φ (s (ν (μ k))))).T - a₀) (G₀.chart (ν (μ k)) b z))
              (fun _ => 0)

/-- The scaled-potential read through a chart is `C^p` at `x` when the radial and coordinate
reads are. -/
theorem scaledPotential_read_contDiffAt {n : ℕ} {Y : ℝ} {X : CodimTwoBadRowGen.{u} E n Y}
    {y : Fin (codimTwoSplitDim n) → ℝ → X.M → ℝ} {t : ℝ}
    {c : ConeHalfModel (codimTwoSplitDim n) → X.M} {x : ConeHalfModel (codimTwoSplitDim n)}
    {p : ℕ} (hq : ContDiffAt ℝ p (fun z => X.radial y t (c z)) x)
    (hy : ∀ j, ContDiffAt ℝ p (fun z => y j t (c z)) x) :
    ContDiffAt ℝ p (fun z => X.scaledPotential t (c z)) x := by
  have he : (fun z => X.scaledPotential t (c z)) =
      fun z => X.radial y t (c z) + ∑ j, y j t (c z) ^ 2 :=
    funext fun z => X.scaledPotential_eq y t (c z)
  rw [he]
  exact hq.add (ContDiffAt.sum fun j _ => (hy j).pow 2)

/-- **The radial drift child from the coordinate transfer and potential drift children.** -/
theorem codimTwoConeSameChartsRadialDrift_of_children {n : ℕ}
    (hC : CodimTwoConeSameChartsCoordTransferStatementGen.{u} E n)
    (hP : CodimTwoConeSameChartsPotentialDriftStatementGen.{u} E n) :
    CodimTwoConeSameChartsRadialDriftStatementGen.{u} E n := by
  intro _ hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs Link _ a₀ ha₀ G₀ a ha b
    w hw M hM hS hI hIn hcompat ν hν D
  obtain ⟨μ₀, hμ₀, hpd⟩ := hP hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs Link a₀ ha₀ G₀
    a ha b w hw M hM hS hI hIn hcompat ν hν D
  obtain ⟨μ₁, hμ₁, hall⟩ := exists_subseq_forall_of_finite
    (fun κ => Nonempty (LimitRowSpacetimeMapsAlong' (fun i => (X i).toLimitRow) φ R C M w hI
      hIn hcompat (s ∘ κ)))
    (fun j κ => MapCInfConvergenceOnCompacts {z | 0 < z.1}
      (fun k z => y (φ (s (κ k))) j ((X (φ (s (κ k)))).T - a) (G₀.chart (κ k) b z))
      (fun z => z.2 j))
    (fun κ μ hμ ⟨D⟩ => ⟨D.subseq hμ⟩)
    (fun j κ μ hμ h => h.comp_subseq hμ)
    (fun j κ hκ ⟨D⟩ => hC hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs Link a₀ ha₀ G₀
      a ha b j w hw M hM hS hI hIn hcompat κ hκ D)
    (ν ∘ μ₀) (hν.comp hμ₀) ⟨D.subseq hμ₀⟩
  refine ⟨μ₀ ∘ μ₁, hμ₀.comp hμ₁, fun K hK hKU p => ?_⟩
  -- the chart reads along `κ = ν ∘ μ₀ ∘ μ₁`
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℕ → ℕ, κ = ν ∘ μ₀ ∘ μ₁ := ⟨_, rfl⟩
  have hκ : StrictMono κ := hκdef ▸ hν.comp (hμ₀.comp hμ₁)
  have hσ : StrictMono (fun i => φ (s i)) := hRC.1.comp hs
  have hsmY : ∀ᶠ k in atTop, ∀ j, ∀ x ∈ K,
      ContDiffAt ℝ p (fun z => y (φ (s (κ k))) j ((X (φ (s (κ k)))).T - a)
        (G₀.chart (κ k) b z)) x ∧
      ContDiffAt ℝ p (fun z => y (φ (s (κ k))) j ((X (φ (s (κ k)))).T - a₀)
        (G₀.chart (κ k) b z)) x :=
    eventually_all.2 fun j =>
      G₀.eventually_coord_contDiffAt_pair hσ htol hsplit ha₀ ha b j hK hKU hκ p
  have hsmQ := G₀.eventually_radial_contDiffAt_pair hσ htol hsplit ha₀ ha b hK hKU hκ p
  have hya : ∀ j, MapCPConvergenceOn K p
      (fun k z => y (φ (s (κ k))) j ((X (φ (s (κ k)))).T - a) (G₀.chart (κ k) b z))
      (fun z => z.2 j) := fun j => hκdef ▸ hall j K hK hKU p
  have hya₀ : ∀ j, MapCPConvergenceOn K p
      (fun k z => y (φ (s (κ k))) j ((X (φ (s (κ k)))).T - a₀) (G₀.chart (κ k) b z))
      (fun z => z.2 j) := fun j => (G₀.coordinate_converges b j K hK hKU p).comp_subseq hκ
  have hL : ∀ j, ∀ x ∈ K, ContDiffAt ℝ p (fun z : ConeHalfModel (codimTwoSplitDim n) =>
      z.2 j) x := fun j x _ =>
    (coneHalfModel_coord_contDiff _ j).contDiffAt.of_le (by exact_mod_cast le_top)
  have hL2 : ∀ j, ∀ x ∈ K, ContDiffAt ℝ p (fun z : ConeHalfModel (codimTwoSplitDim n) =>
      z.2 j * z.2 j) x := fun j x hx => (hL j x hx).mul (hL j x hx)
  -- squares of the coordinates at both ages and their difference
  have hsq : ∀ j, MapCPConvergenceOn K p
      (fun k z => y (φ (s (κ k))) j ((X (φ (s (κ k)))).T - a) (G₀.chart (κ k) b z) *
          y (φ (s (κ k))) j ((X (φ (s (κ k)))).T - a) (G₀.chart (κ k) b z) -
        y (φ (s (κ k))) j ((X (φ (s (κ k)))).T - a₀) (G₀.chart (κ k) b z) *
          y (φ (s (κ k))) j ((X (φ (s (κ k)))).T - a₀) (G₀.chart (κ k) b z))
      (fun z => z.2 j * z.2 j - z.2 j * z.2 j) := fun j =>
    sameCharts_mapCPConvergenceOn_sub
      (mapCPConvergenceOn_mul_of_contDiffAt hK (hya j) (hya j) (hL j) (hL j)
        (hsmY.mono fun _ h x hx => (h j x hx).1) (hsmY.mono fun _ h x hx => (h j x hx).1))
      (mapCPConvergenceOn_mul_of_contDiffAt hK (hya₀ j) (hya₀ j) (hL j) (hL j)
        (hsmY.mono fun _ h x hx => (h j x hx).2) (hsmY.mono fun _ h x hx => (h j x hx).2))
      (hL2 j) (hL2 j)
      (hsmY.mono fun _ h x hx => ⟨(h j x hx).1.mul (h j x hx).1, (h j x hx).2.mul (h j x hx).2⟩)
  have hsum := mapCPConvergenceOn_sum_of_contDiffAt Finset.univ hsq
    (fun j x hx => (hL2 j x hx).sub (hL2 j x hx))
    (hsmY.mono fun _ h x hx j =>
      ((h j x hx).1.mul (h j x hx).1).sub ((h j x hx).2.mul (h j x hx).2))
  have hpd' : MapCPConvergenceOn K p
      (fun k z => (X (φ (s (κ k)))).scaledPotential ((X (φ (s (κ k)))).T - a)
          (G₀.chart (κ k) b z) -
        (X (φ (s (κ k)))).scaledPotential ((X (φ (s (κ k)))).T - a₀) (G₀.chart (κ k) b z))
      (fun _ => 0) := hκdef ▸ (hpd K hK hKU p).comp_subseq hμ₁
  have htot := sameCharts_mapCPConvergenceOn_sub hpd' hsum
    (fun _ _ => contDiffAt_const)
    (fun x hx => ContDiffAt.sum fun j _ => (hL2 j x hx).sub (hL2 j x hx))
    ((hsmY.and hsmQ).mono fun _ h x hx =>
      ⟨(scaledPotential_read_contDiffAt (h.2 x hx).1 fun j => (h.1 j x hx).1).sub
        (scaledPotential_read_contDiffAt (h.2 x hx).2 fun j => (h.1 j x hx).2),
       ContDiffAt.sum fun j _ =>
        ((h.1 j x hx).1.mul (h.1 j x hx).1).sub ((h.1 j x hx).2.mul (h.1 j x hx).2)⟩)
  have hlim : (fun z : ConeHalfModel (codimTwoSplitDim n) => (0 : ℝ) -
      ∑ j, (z.2 j * z.2 j - z.2 j * z.2 j)) = fun _ => 0 := by
    funext z
    simp
  rw [hlim] at htot
  subst hκdef
  convert htot using 1
  funext k z
  simp only [Function.comp_apply,
    CodimTwoBadRowGen.scaledPotential_eq (y := y (φ (s (ν (μ₀ (μ₁ k))))))]
  simp only [Finset.sum_sub_distrib, sq]
  ring

/-- **The radial transfer child from the coordinate transfer and potential drift children.** -/
theorem codimTwoConeSameChartsRadialTransfer_of_children {n : ℕ}
    (hC : CodimTwoConeSameChartsCoordTransferStatementGen.{u} E n)
    (hP : CodimTwoConeSameChartsPotentialDriftStatementGen.{u} E n) :
    CodimTwoConeSameChartsRadialTransferStatementGen.{u} E n :=
  codimTwoConeSameChartsRadialTransfer_of_drift
    (codimTwoConeSameChartsRadialDrift_of_children hC hP)

end RicciFlow.Bamler.Structure
