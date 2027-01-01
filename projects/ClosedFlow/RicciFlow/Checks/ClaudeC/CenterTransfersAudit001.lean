import RicciFlow.Bamler.Structure.LimitRowGlueCenterDensityProof
import RicciFlow.Bamler.Structure.LimitRowGlueCenterKernelProof

/-! Audit (Lane C): axioms, constant closure and frozen binders of
`limitRowGlueCenterDensity` and `limitRowGlueCenterKernel`, scanned for the banned and frontier
name fragments. -/

set_option autoImplicit false
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence RicciFlow.Bamler.Structure
open scoped Manifold ContDiff Topology

#print axioms RicciFlow.Bamler.Structure.limitRowGlueCenterDensity
#print axioms RicciFlow.Bamler.Structure.limitRowGlueCenterKernel

open Lean Elab Command in
/-- Scan the constant closure of a declaration for banned fragments; print the hits. -/
elab "#centertransfers_closure_scan " id:ident : command => do
  let env ← getEnv
  let bad : List String := ["Box210NullEvery", "NashTransfer", "Cor172", "1580", "Gen'_of",
    "RadiusTransfer", "Thm214Nash", "StarCover", "SubseqSmooth", "Thm1528NullEvery",
    "LimitRegularFlat", "LimitRowAlongCapture", "Subconverge", "Cor_RRstar", "sorry",
    "hBoot", "ConeSliceLimit", "FlatLimitScalar", "Prop171Other", "TwoSplitConeLink",
    "bamStruct_thm_2_5", "CodimTwoLimitRegularFlatGen", "hFlatG", "hConeLimG", "hCharts",
    "hOther"]
  let has (s b : String) : Bool := (s.splitOn b).length > 1
  let mut seen : NameSet := {}
  let mut stack : Array Name := #[id.getId]
  let mut hits : Array Name := #[]
  while h : stack.size > 0 do
    let n := stack.back
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    let s := n.toString
    let unif := has s "Unif" && !(has s "Uniform") && !(has s "UnifEigen") && !(has s "UnifLoc")
    if bad.any (has s) || unif then hits := hits.push n
    if let some ci := env.find? n then
      for c in ci.getUsedConstantsAsSet do
        unless seen.contains c do stack := stack.push c
  logInfo m!"{id.getId}: closure size {seen.size}; name hits: {hits.toList}"

#centertransfers_closure_scan RicciFlow.Bamler.Structure.limitRowGlueCenterDensity
#centertransfers_closure_scan RicciFlow.Bamler.Structure.limitRowGlueCenterKernel

/-- The theorems have exactly the frozen statements. -/
example (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    LimitRowGlueCenterDensityStatement.{0} E := limitRowGlueCenterDensity
example (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    LimitRowGlueCenterKernelStatement.{0} E := limitRowGlueCenterKernel

open scoped Classical in
/-- The binders of the frozen density statement, restated verbatim at universe `0`. -/
example (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{0} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{0} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{0, 0} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      ∀ hZ : IsLimitRowSlabLimit Z φ R C, ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)),
      ∀ κ : ℕ → ℕ, StrictMono κ →
        ∀ A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hZ.2.1 κ,
        ∀ D : LimitRowGlueCenterData A,
        ∀ α, ∀ c : R.flow.RegularChart, ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
        MapCInfConvergenceOnCompacts (lrstChartRegion₀ c c' (A.dom α))
          (fun k q => if h : q.1 ∈ c.times then
              (Z (φ (κ k))).K (Z (φ (κ k))).p (Z (φ (κ k))).T
                (lrstSliceRead (D.map k) c c' q.1 h q.2) ((Z (φ (κ k))).T + q.1)
            else 0)
          (fun q => lrstChartFun c (limitRowStarDensity R hZ.2.1) q.1 (c'.symm q.2)) :=
  limitRowGlueCenterDensity

/-- The binders of the frozen kernel statement, restated verbatim at universe `0`. -/
example (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{0} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{0} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{0, 0} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      ∀ hZ : IsLimitRowSlabLimit Z φ R C, ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)),
      ∀ κ : ℕ → ℕ, StrictMono κ →
        ∀ A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hZ.2.1 κ,
        ∀ D : LimitRowGlueCenterData A,
        ∀ α β, ∀ K : Set (R.flow.SpaceTime × R.flow.SpaceTime), IsCompact K →
        (∀ z ∈ K, z.1 ∈ A.dom α ∧ z.2 ∈ A.dom β ∧ (z.2.time : ℝ) < z.1.time) →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ z ∈ K,
          |(Z (φ (κ i))).K (D.map i z.1) ((Z (φ (κ i))).T + z.1.time) (D.map i z.2)
              ((Z (φ (κ i))).T + z.2.time) - R.flow.regularPartHeatKernel z.1 z.2| < ε :=
  limitRowGlueCenterKernel
