/-
Copyright (c) 2026 Yuan Liao. All rights reserved.
No license is granted by this file.
Authors: Yuan Liao (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.MovingMass.Context.Original
import DifferentialGeometry.Geometry.Connection.Laplacian.ConnectionLaplacian
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricDeriv
import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Scalar.Barrier

/-!
# Moving-source terminal trace on the actual physical vector evolution

Source proposal. The original output is retained in full, with its two different
terminal limits, its actual composed measures and its ambient tangent bundle.
The moving-domain solvers and coherent row are separate construction inputs.
-/

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open scoped ContDiff ENNReal Manifold Topology

namespace Yuan.MovingSourceTrace

universe uE uH uM

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type uM} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}

/-- A real field on the original cotangent bundle. -/
abbrev CovectorField (I : ModelWithCorners ℝ E H) (M : Type uM)
    [TopologicalSpace M] [ChartedSpace H M] :=
  (x : M) → TangentSpace I x →L[ℝ] ℝ

/-- A real field on the original tangent bundle. -/
abbrev VectorField (I : ModelWithCorners ℝ E H) (M : Type uM)
    [TopologicalSpace M] [ChartedSpace H M] :=
  (x : M) → TangentSpace I x

/-- Use the same Borel space as the frozen physical statement. -/
private local instance physicalMeasurableSpace : MeasurableSpace M := borel M
/-- Use the actual topology underlying physical volume. -/
private local instance physicalBorelSpace : BorelSpace M := ⟨rfl⟩

/-- Original physical volume at the indicated clock. -/
abbrev μ (S : SolutionOn (I := I) (M := M) D) (r : ℝ) :=
  riemannianVolumeMeasure I M (S.base.metric r)

/-- The density is the nonnegative actual later-pole row on the same solution. -/
abbrev ν (S : SolutionOn (I := I) (M := M) D) (k : ℝ → M → ℝ) (r : ℝ) :=
  (μ S r).withDensity (fun x => ENNReal.ofReal (k r x))

/-- Pointwise physical cometric pairing of two actual covectors. -/
def covPair (g : SmoothRiemannianMetric I M) (x : M)
    (a b : TangentSpace I x →L[ℝ] ℝ) : ℝ :=
  inner0S g x 1 (dualToCotangent a.toLinearMap) (dualToCotangent b.toLinearMap)

/-- The pointwise physical cometric norm. -/
def covNorm (g : SmoothRiemannianMetric I M) (x : M)
    (a : TangentSpace I x →L[ℝ] ℝ) : ℝ := Real.sqrt (covPair g x a a)

/-- The pointwise physical metric norm. -/
def vecNorm (g : SmoothRiemannianMetric I M) (x : M) (v : TangentSpace I x) : ℝ :=
  Real.sqrt (g.inner x v v)

/-- Smooth compact tests are literal fields in the original total space. -/
def CompactSmoothCovector (β : CovectorField I M) : Prop :=
  ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
    (fun x => (⟨x, β x⟩ : TotalSpace (E →L[ℝ] ℝ) (fun y : M => TangentSpace I y →L[ℝ] ℝ))) ∧
  ∃ K : Set M, IsCompact K ∧ ∀ x ∉ K, β x = 0

/-- Bounded Borel input on one physical source slice with its actual cometric. -/
def BoundedBorelCovector (g : SmoothRiemannianMetric I M) (β : CovectorField I M) : Prop :=
  letI : MeasurableSpace (TotalSpace (E →L[ℝ] ℝ)
      (fun y : M => TangentSpace I y →L[ℝ] ℝ)) := borel _
  Measurable (fun x => (⟨x, β x⟩ : TotalSpace (E →L[ℝ] ℝ)
    (fun y : M => TangentSpace I y →L[ℝ] ℝ))) ∧
  ∃ B : ℝ, 0 ≤ B ∧ ∀ x, covNorm g x (β x) ≤ B

/-- Actual terminal L∞ representative before any choice of a bounded Borel version. -/
def TerminalVectorData (S : SolutionOn (I := I) (M := M) D)
    (c : ℝ) (k : ℝ → M → ℝ) (terminal : VectorField I M) (L : ℝ) : Prop :=
  letI : MeasurableSpace (TangentBundle I M) := borel _
  AEMeasurable (fun x => (⟨x, terminal x⟩ : TangentBundle I M)) (ν S k c) ∧
  ∀ᵐ x ∂(ν S k c), vecNorm (S.base.metric c) x (terminal x) ≤ L

/-- Raw signed weighted evaluation, with no time-dependent identification of fibres. -/
def weightedPair (S : SolutionOn (I := I) (M := M) D) (k : ℝ → M → ℝ)
    (r : ℝ) (β : CovectorField I M) (V : VectorField I M) : ℝ :=
  ∫ x, β x (V x) ∂(ν S k r)

/-- The genuine weighted squared physical norm. -/
def weightedSquare (S : SolutionOn (I := I) (M := M) D) (k : ℝ → M → ℝ)
    (r : ℝ) (V : VectorField I M) : ℝ :=
  ∫ x, (S.base.metric r).inner x (V x) (V x) ∂(ν S k r)

/-- Regular relatively compact domains on the same ambient regular locus. The
    smooth defining functions at the frontier are actual ambient submersions. -/
structure RegularExhaustion where
  /-- The actual open domains in the exhaustion. -/
  Ω : ℕ → Set M
  /-- Each exhaustion domain is open in the original topology. -/
  open_domain : ∀ n, IsOpen (Ω n)
  /-- Each domain has compact closure in the original manifold. -/
  compact_closure : ∀ n, IsCompact (closure (Ω n))
  /-- Taking closure and then interior recovers the same domain. -/
  regular_open : ∀ n, interior (closure (Ω n)) = Ω n
  /-- The closure of each domain lies in the next domain. -/
  nested : ∀ n, closure (Ω n) ⊆ Ω (n + 1)
  /-- The domains exhaust the original carrier. -/
  exhaustive : (⋃ n, Ω n) = univ
  /-- Each boundary point admits a smooth defining submersion. -/
  smooth_frontier : ∀ n x, x ∈ frontier (Ω n) →
    ∃ (U : Set M) (φ : M → ℝ), IsOpen U ∧ x ∈ U ∧
      ContMDiffOn I 𝓘(ℝ) ∞ φ U ∧
      (∀ y ∈ U, y ∈ Ω n ↔ φ y < 0) ∧ φ x = 0 ∧ mfderiv I 𝓘(ℝ) φ x ≠ 0

variable [BoundarylessManifold I M]

/-- Exact forward Hodge operator on the actual metric, with the covector Ricci action. -/
def hodgeRhs (g : SmoothRiemannianMetric I M) (β : CovectorField I M) : CovectorField I M :=
  fun x => connLaplacianOneForm g β x - (β x).comp (ricciSharp g x)

/-- Dirichlet paths for compatible compact smooth data. The time derivatives use
    the original ambient smooth extensions, whose restrictions are the solutions. -/
structure SmoothDomainCovector
    (S : SolutionOn (I := I) (M := M) D) (Ω : Set M) (b c : ℝ) (β : CovectorField I M) where
  /-- The actual time-dependent covector field on the ambient carrier. -/
  path : ℝ → CovectorField I M
  /-- The initial trace agrees with the supplied covector on the closed domain. -/
  compatible_trace : ∀ x ∈ closure Ω, path b x = β x
  /-- The covector vanishes on the lateral boundary for the whole time interval. -/
  zero_lateral : ∀ r ∈ Icc b c, ∀ x ∈ frontier Ω, path r x = 0
  /-- The total-space section is continuous on the closed space-time cylinder. -/
  continuous_cylinder : ContinuousOn
    (fun p : ℝ × M => (⟨p.2, path p.1 p.2⟩ :
      TotalSpace (E →L[ℝ] ℝ) (fun y : M => TangentSpace I y →L[ℝ] ℝ)))
    (Icc b c ×ˢ closure Ω)
  /-- Every positive-time spatial slice is smooth on the domain. -/
  spatial_smooth : ∀ r ∈ Ioc b c, ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
    (fun x => (⟨x, path r x⟩ : TotalSpace (E →L[ℝ] ℝ)
      (fun y : M => TangentSpace I y →L[ℝ] ℝ))) Ω
  /-- Evaluation on each tangent vector satisfies the physical Hodge heat equation. -/
  heat_equation : ∀ r ∈ Ioc b c, ∀ x ∈ Ω, ∀ v : TangentSpace I x,
    HasDerivAt (fun t => path t x v) (hodgeRhs (S.base.metric r) (path r) x v) r

/-- The finite-domain path constructor and genuine local exhaustion limit.
    The convergence is evaluated in the actual output clock's cometric. -/
structure MovingHodgeOn
    (S : SolutionOn (I := I) (M := M) D) (s c : ℝ) (X : RegularExhaustion (I := I) (M := M)) where
  /-- The actual limiting Hodge evolution on the original covector fields. -/
  heat : ℝ → ℝ → CovectorField I M → CovectorField I M
  /-- The finite-domain solver for compatible compact smooth covectors. -/
  solveCompatible : ∀ n b, b ∈ Ico s c → ∀ β : CovectorField I M,
    CompactSmoothCovector β →
    (∀ x ∉ X.Ω n, β x = 0) → SmoothDomainCovector S (X.Ω n) b c β
  /-- The actual finite-domain forward values for general bounded measurable data. -/
  domainHeat : ℕ → ℝ → ℝ → CovectorField I M → CovectorField I M
  /-- Smooth finite paths are the same domains and the same operator. -/
  compatible_endpoint : ∀ n b hb β hβ hsupp, ∀ x ∈ X.Ω n,
    (solveCompatible n b hb β hβ hsupp).path c x = domainHeat n b c β x
  /-- The bound used when passing the physical signed pairings for bounded data. -/
  bounded_domain : ∀ β (C : ℝ), 0 ≤ C → ∀ b ∈ Ico s c,
    (∀ x, covNorm (S.base.metric b) x (β x) ≤ C) →
    ∀ n x, covNorm (S.base.metric c) x (domainHeat n b c β x) ≤ C
  /-- Raw local convergence on points of the regular locus. -/
  bounded_local_limit : ∀ β, ∀ b ∈ Ico s c,
    BoundedBorelCovector (S.base.metric b) β → ∀ x,
    Tendsto (fun n => domainHeat n b c β x) atTop (𝓝 (heat b c β x))
  /-- Bounded Borel inputs have bounded Borel output at the target metric. -/
  bounded_output_measurable : ∀ β, ∀ b ∈ Ico s c,
    BoundedBorelCovector (S.base.metric b) β → BoundedBorelCovector (S.base.metric c) (heat b c β)
  /-- The finite-domain values converge pointwise for compact smooth inputs. -/
  compact_local_limit : ∀ β, CompactSmoothCovector β → ∀ b ∈ Ico s c, ∀ x,
    Tendsto (fun n => domainHeat n b c β x) atTop (𝓝 (heat b c β x))

/-- Exact source-slab scalar construction port. The bounded ambient propagation
    is the same local limit of the genuine zero-boundary solutions. The initial
    trace uses the independently fixed source physical measure on each compact. -/
structure ScalarDirichletFamily
    (S : SolutionOn (I := I) (M := M) D) (s pole : ℝ)
    (X : RegularExhaustion (I := I) (M := M)) where
  /-- The ambient scalar evolution for bounded measurable data. -/
  bounded : ℝ → ℝ → (M → ℝ) → M → ℝ
  /-- The scalar evolution on each actual zero-boundary domain. -/
  dirichlet : ℕ → ℝ → ℝ → (M → ℝ) → M → ℝ
  /-- The finite-domain field satisfies the scalar heat equation in the interior. -/
  interior_pde : ∀ n b r, b ∈ Ico s pole → r ∈ Ioc b pole → b ∈ D.regular → r ∈ D.regular →
    ∀ f, Measurable f → (∃ B : ℝ, ∀ x, |f x| ≤ B) → ∀ x ∈ X.Ω n,
    HasDerivAt (fun t => dirichlet n b t f x)
      (laplacian (LeviCivita (S.base.metric r)) (S.base.metric r) (dirichlet n b r f) x) r
  /-- The finite-domain scalar field vanishes on its lateral boundary. -/
  lateral_zero : ∀ n b r f, b ∈ Ico s pole → r ∈ Ioc b pole → b ∈ D.regular → r ∈ D.regular →
    ∀ x ∈ frontier (X.Ω n), dirichlet n b r f x = 0
  /-- The initial trace converges in the actual source physical squared integral. -/
  source_trace : ∀ n b, b ∈ Ico s pole → b ∈ D.regular → ∀ f, Measurable f →
    (∃ B : ℝ, ∀ x, |f x| ≤ B) →
    Tendsto (fun r => ∫ x in X.Ω n, |dirichlet n b r f x - f x| ^ 2 ∂(μ S b))
      (𝓝[>] b) (𝓝 0)
  /-- The finite-domain scalar values converge to the same ambient evolution. -/
  local_limit : ∀ b r, b ∈ Ico s pole → r ∈ Ioc b pole → b ∈ D.regular → r ∈ D.regular →
    ∀ f, Measurable f → (∃ B : ℝ, ∀ x, |f x| ≤ B) → ∀ x,
    Tendsto (fun n => dirichlet n b r f x) atTop (𝓝 (bounded b r f x))

/-- The actual scalar transition and its later-pole physical row, with its pole
    still beyond c. The probability and coherence come from the scalar producer. -/
structure CoherentLaterPole
    (S : SolutionOn (I := I) (M := M) D) (s c : ℝ) (X : RegularExhaustion (I := I) (M := M)) where
  /-- The original later pole time. -/
  pole : ℝ
  /-- The pole is strictly beyond the target time. -/
  later : c < pole
  /-- The scalar Dirichlet family on the same exhaustion and time slab. -/
  scalar : ScalarDirichletFamily S s pole X
  /-- The scalar kernel with its original source and target points. -/
  kernel : ℝ → ℝ → M → M → ℝ
  /-- The scalar kernel is nonnegative on every regular forward time pair. -/
  kernel_nonnegative : ∀ b r, b ∈ Ico s pole → r ∈ Ioc b pole → b ∈ D.regular → r ∈ D.regular →
    ∀ x y, 0 ≤ kernel b r x y
  /-- Each regular forward kernel is smooth on the product manifold. -/
  kernel_smooth : ∀ b r, b ∈ Ico s pole → r ∈ Ioc b pole → b ∈ D.regular → r ∈ D.regular →
    ContMDiff (I.prod I) 𝓘(ℝ) ∞ (fun p : M × M => kernel b r p.1 p.2)
  /-- The kernel represents the scalar evolution using source physical volume. -/
  physical_kernel : ∀ b r, b ∈ Icc s pole → r ∈ Icc s pole → b ∈ D.regular → r ∈ D.regular → b < r →
    ∀ f, Measurable f → (∃ C : ℝ, ∀ x, |f x| ≤ C) → ∀ y,
      Integrable (fun x => kernel b r x y * f x) (μ S b) ∧
      scalar.bounded b r f y = ∫ x, kernel b r x y * f x ∂(μ S b)
  /-- The same later-pole density row used throughout the weighted pairings. -/
  k : ℝ → M → ℝ
  /-- A regular point pole is one realization. The genuine singular-pole
      supplier may instead produce the same row as a limit of actual proper
      point rows, without requiring the later pole to be regular. -/
  actual_row :
    (pole ∈ D.regular ∧ ∃ y : M, ∀ r ∈ Icc s c, ∀ x, k r x = kernel r pole x y) ∨
    ∃ (p : ℕ → ℝ) (y : ℕ → M),
      (∀ n, c < p n ∧ p n ≤ pole ∧ p n ∈ D.regular) ∧
      Tendsto p atTop (𝓝 pole) ∧
      ∀ r ∈ Icc s c, ∀ x, Tendsto (fun n => kernel r (p n) x (y n)) atTop (𝓝 (k r x))
  /-- The later-pole row is strictly positive on the closed time slab. -/
  positive : ∀ r ∈ Icc s c, ∀ x, 0 < k r x
  /-- The density row is smooth in the original space-time geometry. -/
  smooth_row : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
    (fun p : ℝ × M => k p.1 p.2) (Icc s c ×ˢ univ)
  /-- Each weighted physical slice has mass one. -/
  probability : ∀ r ∈ Icc s c, (ν S k r) univ = 1
  /-- The row satisfies the backward scalar equation with scalar-curvature reaction. -/
  adjoint_pde : ∀ r ∈ Ioo s c, ∀ x,
    HasDerivAt (fun t => k t x)
      (-laplacian (LeviCivita (S.base.metric r)) (S.base.metric r) (k r) x +
        S.scalar r x * k r x) r
  /-- Scalar propagation preserves integration against the same density row. -/
  coherent : ∀ b r, b ∈ Icc s c → r ∈ Icc s c → b < r →
    ∀ f, Measurable f → (∃ C : ℝ, ∀ x, |f x| ≤ C) →
      Integrable f (ν S k b) ∧ Integrable (scalar.bounded b r f) (ν S k r) ∧
        (∫ x, scalar.bounded b r f x ∂(ν S k r)) = ∫ x, f x ∂(ν S k b)

/-- Reconstruction by division by the actual positive row and the exact original
    terminal datum on its prescribed endpoint. No terminal limit is an input. -/
def reconstruct (k : ℝ → M → ℝ) (c : ℝ) (terminal : VectorField I M)
    (J : ℝ → VectorField I M) : ℝ → VectorField I M :=
  fun r x => if r < c then (k r x)⁻¹ • J r x else terminal x

/-- Pointwise squared covariant derivative in the true Levi-Civita connection. -/
def vectorEnergyDensity (g : SmoothRiemannianMetric I M) (V : VectorField I M) (x : M) : ℝ :=
  ∑ i : Fin (Module.finrank ℝ E),
    let w := (LeviCivita g).toFun V x (smoothOrthoFrame g x i x)
    g.inner x w w

/-- Independent adjoint construction on the same domains and row. These are
    raw physical-volume finite-domain pairings and convergence of the constructed
    fields, before either global terminal trace. This is a producer interface. -/
structure AdjointExhaustionData
    (S : SolutionOn (I := I) (M := M) D) {s c : ℝ} {X : RegularExhaustion (I := I) (M := M)}
    (Hf : MovingHodgeOn S s c X) (K : CoherentLaterPole S s c X)
    (terminal : VectorField I M) (L : ℝ) where
  /-- The actual limiting vector density before division by the positive row. -/
  densityLimit : ℝ → VectorField I M
  /-- The finite-domain vector densities on the original carrier. -/
  J : ℕ → ℝ → VectorField I M
  /-- Each J is the actual finite-domain physical density, extended by zero. -/
  support : ∀ n r, ∀ x ∉ X.Ω n, J n r x = 0
  /-- The prescribed terminal density uses the very same later-pole row. -/
  terminal_density : ∀ n, (J n c) =ᵐ[(μ S c).restrict (X.Ω n)]
    fun x => K.k c x • terminal x
  /-- The finite-domain densities satisfy the actual backward vector equation. -/
  density_pde : ∀ n r, r ∈ Ioo s c → ∀ x ∈ X.Ω n,
    HasDerivAt (fun b => J n b x)
      (-connLaplacianVector (S.base.metric r) (J n r) x +
        ricciSharp (S.base.metric r) x (J n r x) + S.scalar r x • J n r x) r
  /-- The finite-domain densities converge pointwise at each proper time. -/
  density_limit : ∀ b ∈ Ico s c, ∀ x,
    Tendsto (fun n => J n b x) atTop (𝓝 (densityLimit b x))
  /-- The limiting density has the required interior spatial and time smoothness. -/
  density_smooth : Yuan.AdjointLower.Original.ActualInteriorVectorSmoothness (I := I)
    s c densityLimit
  /-- Division by the same positive row gives the prescribed physical vector bound. -/
  bound_domain : ∀ n b, b ∈ Ico s c → ∀ x,
    vecNorm (S.base.metric b) x ((K.k b x)⁻¹ • J n b x) ≤ L
  /-- Finite-domain duality is the raw physical Hilbert pairing, with the same
      Hodge solver and with terminal input k(c)·terminal, before division by k. -/
  finite_duality : ∀ n b, b ∈ Ico s c → ∀ β, BoundedBorelCovector (S.base.metric b) β →
    Integrable (fun x => β x (J n b x)) (μ S b) ∧
    Integrable (fun x => Hf.domainHeat n b c β x (J n c x)) (μ S c) ∧
    (∫ x, β x (J n b x) ∂(μ S b)) =
      ∫ x, Hf.domainHeat n b c β x (J n c x) ∂(μ S c)
  /-- Squared covariant derivative of exactly this V, in the time-specific metric. -/
  covariantEnergy : ℝ → ℝ
  /-- The energy is the physical squared covariant derivative of the reconstructed field. -/
  covariantEnergy_def : ∀ r ∈ Ico s c,
    covariantEnergy r = ∫ x, vectorEnergyDensity (S.base.metric r)
      (reconstruct K.k c terminal densityLimit r) x ∂(ν S K.k r)
  /-- The displayed physical energy density is integrable on almost every slice. -/
  covariantEnergy_integrable_slice : ∀ᵐ r ∂(volume.restrict (Icc s c)),
    Integrable (vectorEnergyDensity (S.base.metric r) (reconstruct K.k c terminal densityLimit r))
      (ν S K.k r)
  /-- The reconstructed field satisfies the exact weighted proper-time energy identity. -/
  finite_gap_energy : ∀ a b, s ≤ a → a ≤ b → b < c →
    weightedSquare S K.k a (reconstruct K.k c terminal densityLimit a) +
      2 * (∫ r in a..b, covariantEnergy r) =
      weightedSquare S K.k b (reconstruct K.k c terminal densityLimit b)
  /-- Derived independently by finite-domain Fatou, before terminal limits. -/
  domain_energy_upper : ∀ b ∈ Ico s c,
    weightedSquare S K.k b (reconstruct K.k c terminal densityLimit b) ≤
    weightedSquare S K.k c terminal
  /-- The covariant energy is integrable over the full closed time interval. -/
  energy_integrable : IntegrableOn covariantEnergy (Icc s c)
  /-- The covariant energy is nonnegative at each proper time. -/
  energy_nonnegative : ∀ r ∈ Ico s c, 0 ≤ covariantEnergy r

/-- The one actual path used throughout the output. -/
abbrev AdjointExhaustionData.V {S : SolutionOn (I := I) (M := M) D}
    {s c : ℝ} {X : RegularExhaustion (I := I) (M := M)} {Hf : MovingHodgeOn S s c X}
    {K : CoherentLaterPole S s c X} {terminal : VectorField I M} {L : ℝ}
    (A : AdjointExhaustionData S Hf K terminal L) :=
  reconstruct K.k c terminal A.densityLimit

/-- Literal frozen output, assembled with the actual path and actual row. -/
abbrev OriginalTraceOutput (S : SolutionOn (I := I) (M := M) D)
    (s c : ℝ) (k : ℝ → M → ℝ) (terminal : VectorField I M) (V : ℝ → VectorField I M) : Prop :=
  Yuan.AdjointLower.Original.WeightedVectorTraceOutputs (I := I) S s c k terminal V

/-- New target extends the exact output with the signed weighted identity, its
    moving-source rate and the full terminal energy identity for those same fields. -/
def MovingSourceTraceConclusion
    (S : SolutionOn (I := I) (M := M) D) {s c : ℝ} {X : RegularExhaustion (I := I) (M := M)}
    {Hf : MovingHodgeOn S s c X} {K : CoherentLaterPole S s c X}
    {terminal : VectorField I M} {L : ℝ} (A : AdjointExhaustionData S Hf K terminal L) : Prop :=
  OriginalTraceOutput S s c K.k terminal A.V ∧
  (∀ b ∈ Ico s c, ∀ β, BoundedBorelCovector (S.base.metric b) β →
    Integrable (fun x => β x (A.V b x)) (ν S K.k b) ∧
    Integrable (fun x => Hf.heat b c β x (terminal x)) (ν S K.k c) ∧
    weightedPair S K.k b β (A.V b) = weightedPair S K.k c (Hf.heat b c β) terminal) ∧
  (∀ β : CovectorField I M, CompactSmoothCovector β →
    ∃ Cβ : ℝ, 0 ≤ Cβ ∧ ∀ b ∈ Ico s c,
      Integrable (fun x => Hf.heat b c β x (terminal x)) (ν S K.k c) ∧
      weightedPair S K.k b β (A.V b) = weightedPair S K.k c (Hf.heat b c β) terminal ∧
      |weightedPair S K.k b β (A.V b) - weightedPair S K.k c β terminal| ≤ L * Cβ * (c-b)) ∧
  (∀ a ∈ Ico s c,
    weightedSquare S K.k a (A.V a) + 2 * (∫ r in a..c, A.covariantEnergy r) =
      weightedSquare S K.k c terminal)

omit [BoundarylessManifold I M] in
/-- Full construction interface preserving the same physical original context. -/
def MovingSourceTraceContract [I.Boundaryless] : Prop :=
  letI : BoundarylessManifold I M :=
    ModelWithCorners.instBoundarylessManifold (I := I) (M := M)
  ∀ (S : SolutionOn (I := I) (M := M) D) (s c : ℝ), s < c →
    IsSolutionOn S → Icc s c ⊆ D.regular →
    ∀ (X : RegularExhaustion (I := I) (M := M)) (Hf : MovingHodgeOn S s c X)
      (K : CoherentLaterPole S s c X) (terminal : VectorField I M) (L : ℝ), 0 ≤ L →
      TerminalVectorData S c K.k terminal L →
      ∀ A : AdjointExhaustionData S Hf K terminal L, MovingSourceTraceConclusion S A

end Yuan.MovingSourceTrace
