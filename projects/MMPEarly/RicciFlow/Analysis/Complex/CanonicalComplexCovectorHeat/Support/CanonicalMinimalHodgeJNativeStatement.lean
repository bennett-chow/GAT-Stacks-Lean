/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import RicciFlow.Analysis.Complex.CanonicalComplexCovectorHeat.Support.CanonicalMinimalHodgeJOriginalStatement
import RicciFlow.Analysis.Complex.CanonicalComplexCovectorHeat.Support.CanonicalMinimalHodgeJConsumerStatement

/-! Complete native presentation and whole-function identity matrix. These aliases
keep every original context and body. No second domain, form or physical measure is
constructed here. SOURCE-only: identities below are prospective statement obligations,
not a claim that a compiler has run. The unique imports prevent shadowing Air's
frozen ProposedContract/OriginalContract modules. -/
noncomputable section
namespace DifferentialGeometry.ComplexDifferential.CanonicalMinimalHodgeJNative
universe uE uM

/-- The entire original `Core` function, including all implicit dictionaries. -/
abbrev Core := @CanonicalMinimalHodgeJOriginal.Core

/-- Whole-function correspondence for `Core`. -/
theorem Core_whole_identity : @Core = @CanonicalMinimalHodgeJOriginal.Core := rfl

/-- The entire original `PhysicalData` function, including all implicit dictionaries. -/
abbrev PhysicalData := @CanonicalMinimalHodgeJOriginal.PhysicalData

/-- Whole-function correspondence for `PhysicalData`. -/
theorem PhysicalData_whole_identity : @PhysicalData =
    @CanonicalMinimalHodgeJOriginal.PhysicalData := rfl

/-- The entire original `J0` function, including all implicit dictionaries. -/
abbrev J0 := @CanonicalMinimalHodgeJOriginal.J0

/-- Whole-function correspondence for `J0`. -/
theorem J0_whole_identity : @J0 = @CanonicalMinimalHodgeJOriginal.J0 := rfl

/-- The entire original `complexScale` function, including all implicit dictionaries. -/
abbrev complexScale := @CanonicalMinimalHodgeJOriginal.complexScale

/-- Whole-function correspondence for `complexScale`. -/
theorem complexScale_whole_identity : @complexScale =
    @CanonicalMinimalHodgeJOriginal.complexScale := rfl

/-- The entire original `complexEnergy` function, including all implicit dictionaries. -/
abbrev complexEnergy := @CanonicalMinimalHodgeJOriginal.complexEnergy

/-- Whole-function correspondence for `complexEnergy`. -/
theorem complexEnergy_whole_identity : @complexEnergy =
    @CanonicalMinimalHodgeJOriginal.complexEnergy := rfl

/-- The entire original `CoreContract` function, including all implicit dictionaries. -/
abbrev CoreContract := @CanonicalMinimalHodgeJOriginal.CoreContract

/-- Whole-function correspondence for `CoreContract`. -/
theorem CoreContract_whole_identity : @CoreContract =
    @CanonicalMinimalHodgeJOriginal.CoreContract := rfl

/-- The entire original `DomainContract` function, including all implicit dictionaries. -/
abbrev DomainContract := @CanonicalMinimalHodgeJOriginal.DomainContract

/-- Whole-function correspondence for `DomainContract`. -/
theorem DomainContract_whole_identity : @DomainContract =
    @CanonicalMinimalHodgeJOriginal.DomainContract := rfl

/-- The entire original `PhysicalContract` function, including all implicit dictionaries. -/
abbrev PhysicalContract := @CanonicalMinimalHodgeJOriginal.PhysicalContract

/-- Whole-function correspondence for `PhysicalContract`. -/
theorem PhysicalContract_whole_identity : @PhysicalContract =
    @CanonicalMinimalHodgeJOriginal.PhysicalContract := rfl

/-- The entire original `ResolventApplication` function, including all implicit dictionaries. -/
abbrev ResolventApplication := @CanonicalMinimalHodgeJOriginal.ResolventApplication

/-- Whole-function correspondence for `ResolventApplication`. -/
theorem ResolventApplication_whole_identity : @ResolventApplication =
    @CanonicalMinimalHodgeJOriginal.ResolventApplication := rfl

/-- The entire original `HeatApplication` function, including all implicit dictionaries. -/
abbrev HeatApplication := @CanonicalMinimalHodgeJOriginal.HeatApplication

/-- Whole-function correspondence for `HeatApplication`. -/
theorem HeatApplication_whole_identity : @HeatApplication =
    @CanonicalMinimalHodgeJOriginal.HeatApplication := rfl

/-- The entire original `ActionContract` function, including all implicit dictionaries. -/
abbrev ActionContract := @CanonicalMinimalHodgeJOriginal.ActionContract

/-- Whole-function correspondence for `ActionContract`. -/
theorem ActionContract_whole_identity : @ActionContract =
    @CanonicalMinimalHodgeJOriginal.ActionContract := rfl

/-- The entire original `NativeContract` function, including all implicit dictionaries. -/
abbrev NativeContract := @CanonicalMinimalHodgeJOriginal.NativeContract

/-- Whole-function correspondence for `NativeContract`. -/
theorem NativeContract_whole_identity : @NativeContract =
    @CanonicalMinimalHodgeJOriginal.NativeContract := rfl

/-- The entire original `ConditionalRealization` function, including all implicit dictionaries. -/
abbrev ConditionalRealization := @CanonicalMinimalHodgeJOriginal.ConditionalRealization

/-- Whole-function correspondence for `ConditionalRealization`. -/
theorem ConditionalRealization_whole_identity : @ConditionalRealization =
    @CanonicalMinimalHodgeJOriginal.ConditionalRealization := rfl

/-- The entire original `GeometricFamily` function, including all implicit dictionaries. -/
abbrev GeometricFamily : Prop := CanonicalMinimalHodgeJOriginal.GeometricFamily.{uE, uM}

/-- Whole-function correspondence for `GeometricFamily`. -/
theorem GeometricFamily_whole_identity : GeometricFamily.{uE, uM} =
    CanonicalMinimalHodgeJOriginal.GeometricFamily.{uE, uM} := rfl

/-- The entire original `complexCovector` function, including all implicit dictionaries. -/
abbrev complexCovector := @CanonicalMinimalHodgeJOriginal.complexCovector

/-- Whole-function correspondence for `complexCovector`. -/
theorem complexCovector_whole_identity : @complexCovector =
    @CanonicalMinimalHodgeJOriginal.complexCovector := rfl

/-- The entire original `FlatCompactConsumer` function, including all implicit dictionaries. -/
abbrev FlatCompactConsumer := @CanonicalMinimalHodgeJOriginal.FlatCompactConsumer

/-- Whole-function correspondence for `FlatCompactConsumer`. -/
theorem FlatCompactConsumer_whole_identity : @FlatCompactConsumer =
    @CanonicalMinimalHodgeJOriginal.FlatCompactConsumer := rfl

/-- The entire original `CurvedProductConsumer` function, including all implicit dictionaries. -/
abbrev CurvedProductConsumer := @CanonicalMinimalHodgeJOriginal.CurvedProductConsumer

/-- Whole-function correspondence for `CurvedProductConsumer`. -/
theorem CurvedProductConsumer_whole_identity : @CurvedProductConsumer =
    @CanonicalMinimalHodgeJOriginal.CurvedProductConsumer := rfl

/-- The entire original `ComplexScalarConsumer` function, including all implicit dictionaries. -/
abbrev ComplexScalarConsumer := @CanonicalMinimalHodgeJOriginal.ComplexScalarConsumer

/-- Whole-function correspondence for `ComplexScalarConsumer`. -/
theorem ComplexScalarConsumer_whole_identity : @ComplexScalarConsumer =
    @CanonicalMinimalHodgeJOriginal.ComplexScalarConsumer := rfl

/-- The entire original `DCCompactScalarConsumer` function, including all implicit dictionaries. -/
abbrev DCCompactScalarConsumer := @CanonicalMinimalHodgeJOriginal.DCCompactScalarConsumer

/-- Whole-function correspondence for `DCCompactScalarConsumer`. -/
theorem DCCompactScalarConsumer_whole_identity : @DCCompactScalarConsumer =
    @CanonicalMinimalHodgeJOriginal.DCCompactScalarConsumer := rfl

/-- The entire original `ZeroDimensionConsumer` function, including all implicit dictionaries. -/
abbrev ZeroDimensionConsumer := @CanonicalMinimalHodgeJOriginal.ZeroDimensionConsumer

/-- Whole-function correspondence for `ZeroDimensionConsumer`. -/
theorem ZeroDimensionConsumer_whole_identity : @ZeroDimensionConsumer =
    @CanonicalMinimalHodgeJOriginal.ZeroDimensionConsumer := rfl

/-- The entire original `EmptyConsumer` function, including all implicit dictionaries. -/
abbrev EmptyConsumer := @CanonicalMinimalHodgeJOriginal.EmptyConsumer

/-- Whole-function correspondence for `EmptyConsumer`. -/
theorem EmptyConsumer_whole_identity : @EmptyConsumer =
    @CanonicalMinimalHodgeJOriginal.EmptyConsumer := rfl

/-- The entire original `ConsumerContract` function, including all implicit dictionaries. -/
abbrev ConsumerContract := @CanonicalMinimalHodgeJOriginal.ConsumerContract

/-- Whole-function correspondence for `ConsumerContract`. -/
theorem ConsumerContract_whole_identity : @ConsumerContract =
    @CanonicalMinimalHodgeJOriginal.ConsumerContract := rfl

/-- Every geometric conclusion and all six consumers, without a dropped conjunct. -/
def FullContract : Prop := GeometricFamily.{uE,uM} ∧ ConsumerContract
/-- Full conjunction correspondence, not merely pointwise theorem names. -/
theorem FullContract_whole_identity : FullContract.{uE,uM} =
    CanonicalMinimalHodgeJOriginal.FullContract.{uE,uM} := rfl
end DifferentialGeometry.ComplexDifferential.CanonicalMinimalHodgeJNative
