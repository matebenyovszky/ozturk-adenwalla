# From the paper to Lean

The table uses the numbering of the preprint. The source links point to theorem statements. The proof of a stronger bound can use a different argument from the text.

| Paper item | Lean declaration | Source |
| --- | --- | --- |
| Definitions | `Erdos1189.irreducible_iff` | [ErdosBridge.lean, line 38](ErdosBridge.lean#L38) |
| 2 | `Deletion.allMinimal_iff` | [ScalarFiniteThreshold.lean, line 19](ScalarFiniteThreshold.lean#L19) |
| 2 | `Deletion.ozturk104_iff` | [ScalarFiniteThreshold.lean, line 9](ScalarFiniteThreshold.lean#L9) |
| 3 | `Deletion.Rho.sixIff` | [RhoFinal.lean, line 7](RhoFinal.lean#L7) |
| 3 | `Deletion.Rho.fullSpectrum` | [RhoFinal.lean, line 13](RhoFinal.lean#L13) |
| 3 | `Deletion.Rho.sixPositive` | [RhoEmbed.lean, line 10](RhoEmbed.lean#L10) |
| 3 | `Deletion.Rho.exactlyFive` | [RhoEmbed.lean, line 67](RhoEmbed.lean#L67) |
| 3 | `Deletion.Rho.exactEmbedding` | [RhoEmbedding.lean, line 11](RhoEmbedding.lean#L11) |
| 17(1) | `Deletion.splitLower` | [SplitBound.lean, line 20](SplitBound.lean#L20) |
| 17(1) | `Deletion.coprimeSplit` | [SplitBound.lean, line 87](SplitBound.lean#L87) |
| 17(2) | `Deletion.GridCover.shortSplit` | [Tower.lean, line 38](Tower.lean#L38) |
| 17(3) | `Deletion.SplitEight.counterexample` | [SplitEight.lean, line 81](SplitEight.lean#L81) |
| 17(3) | `Deletion.smallSplit` | [SmallSplit.lean, line 63](SmallSplit.lean#L63) |
| 18(1) | `Deletion.BinarySizes.partOne` | [BinarySeeds.lean, line 41](BinarySeeds.lean#L41) |
| 18(2) | `Deletion.BinarySizes.partTwo` | [EightComplete.lean, line 41](EightComplete.lean#L41) |
| 18(3) | `Deletion.BinarySizes.partThree` | [BinaryAll.lean, line 52](BinaryAll.lean#L52) |
| 18(3) | `Deletion.BinarySizes.diagonalRange` | [BinaryRanges.lean, line 17](BinaryRanges.lean#L17) |
| 18(3) | `Deletion.BinarySizes.freeRange` | [BinaryRanges.lean, line 21](BinaryRanges.lean#L21) |
| 18(3) | `Deletion.BinarySizes.fixedRange` | [BinaryRanges.lean, line 28](BinaryRanges.lean#L28) |
| 18(4) | `Deletion.BinarySizes.partFour` | [BinaryDiscount.lean, line 52](BinaryDiscount.lean#L52) |
| 21 | `Deletion.Block.correspondence` | [BlockOrder.lean, line 60](BlockOrder.lean#L60) |
| 21 | `Deletion.Block.order` | [BlockOrder.lean, line 26](BlockOrder.lean#L26) |
| 22 | `Deletion.adenwalla` | [Spectrum.lean, line 120](Spectrum.lean#L120) |
| 22 | `Deletion.AuditData.exactThreshold` | [AuditFinal.lean, line 12](AuditFinal.lean#L12) |
| 23 | `Deletion.increase` | [Monotone.lean, line 83](Monotone.lean#L83) |
| 23 | `Deletion.proposition23` | [Maximum.lean, line 41](Maximum.lean#L41) |
| 23 | `Erdos1189.monoStrong` | [ErdosBridge.lean, line 61](ErdosBridge.lean#L61) |
| 24 | `Deletion.Frame.proposition24` | [Frame.lean, line 78](Frame.lean#L78) |
| 25 | `Erdos1189.secondOrder` | [SecondOrder.lean, line 23](SecondOrder.lean#L23) |
| 25-consequence | `Erdos1189.surplusCutoff` | [SecondLimit.lean, line 11](SecondLimit.lean#L11) |
| 25-consequence | `Erdos1189.surplusEventually` | [SecondLimit.lean, line 23](SecondLimit.lean#L23) |
| 25 | `Erdos1189.lowerLimit` | [LowerLimit.lean, line 40](LowerLimit.lean#L40) |
| 25 | `Erdos1189.upperLimit` | [UpperLimit.lean, line 63](UpperLimit.lean#L63) |
| Explicit-estimate | `Erdos1189.halfLog` | [HalfLog.lean, line 56](HalfLog.lean#L56) |
