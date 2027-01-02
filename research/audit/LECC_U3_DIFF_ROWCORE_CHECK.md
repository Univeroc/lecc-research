# 逐对行交集恒定的缩星定理 · Lean 核验

2027-01-01。见[数学报告](LECC_U3_DIFF_ROWCORE.md)。命名空间为 `U3DiffPrivate.RowCore`。

- [localRule](LECC_U3_DIFF_PARTIAL.lean) 在任意行子集上先选标记，再对所有达到阈值的口色证明可延拓。其依赖 [Pad.same](LECC_U3_DIFF_PARTIAL.lean) 证明辅助行不会改变口色中未命中的名字集合。
- [All.uniform、All.embedded、hard_component](LECC_U3_DIFF_ROWCORE.lean) 分别给出全矩形的预选标记、原图真列表解和同一分量上的四项必要条件。图接口沿用 [Mixed](LECC_U3_DIFF_MIXED.lean) 的较少边图归纳前提及实际嵌入条件。
- 以全新输出目录按下列顺序逐个运行 `lean -DwarningAsError=true -o <输出目录>/<模块>.olean <模块>.lean`。本轮重编以下十五个新增模块，复用先前 [COLUMNS](LECC_U3_DIFF_COLUMNS.lean)、[MIXED](LECC_U3_DIFF_MIXED.lean) 及其依赖和 mathlib 缓存。全部退出码为零。以下 41 条公理打印用于检查实际依赖。每个文件后的十六进制串为该源文件的 SHA-256。
- 未做第三方人工复核。这里没有给出任意变化交集的解法，也没有推出假想最小反例含这样的完全二部片。一般静态 LECC 仍未由此证明。

## 构建顺序和公理输出

```text
Lean (version 4.35.0, x86_64-w64-windows-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)
LECC_U3_DIFF_MULTIPLICITY.lean C873234C73CB4E7CAF0EEC5F772DD4D28324898380CEC730921538A85F8A382E
'U3DiffPrivate.RowCore.Matrix.Fits.decompose' depends on axioms: [propext, Classical.choice, Quot.sound]
'U3DiffPrivate.RowCore.Matrix.First.decompose' depends on axioms: [propext, Classical.choice, Quot.sound]
LECC_U3_DIFF_VETO.lean FCC20F1135A3E292C03D296A6540E232141DA770B6D858B5BAF903B85243CDD3
'U3DiffPrivate.RowCore.Phase.fit' depends on axioms: [propext, Classical.choice, Quot.sound]
'U3DiffPrivate.RowCore.Phase.special' depends on axioms: [propext, Classical.choice, Quot.sound]
LECC_U3_DIFF_ASSIGN.lean D79335AEBCC8F623C423A73C7B63F89B98BD0FD22FDDDF075D05154ADEF7F3BD
'U3DiffPrivate.RowCore.SlotBoard.size' depends on axioms: [propext, Classical.choice, Quot.sound]
'U3DiffPrivate.RowCore.SlotBoard.first' depends on axioms: [propext, Classical.choice, Quot.sound]
'U3DiffPrivate.RowCore.row_permutation' depends on axioms: [propext, Classical.choice, Quot.sound]
'U3DiffPrivate.RowCore.Phase.outside' depends on axioms: [propext, Classical.choice, Quot.sound]
'U3DiffPrivate.RowCore.Phase.inside' depends on axioms: [propext, Classical.choice, Quot.sound]
'U3DiffPrivate.RowCore.place' depends on axioms: [propext, Classical.choice, Quot.sound]
LECC_U3_DIFF_FINISH.lean 94F164E58F4A6406990D410F8A4297BC52D1BBF1A2D03EEB2DF5CD673874BFA7
'U3DiffPrivate.RowCore.Placed.reserve' depends on axioms: [propext, Classical.choice, Quot.sound]
'U3DiffPrivate.RowCore.Ready.ordinary' depends on axioms: [propext, Classical.choice, Quot.sound]
LECC_U3_DIFF_RANKS.lean 7B58812023D252B257B6390C84625F1D13B87A91B462BC2200A0E879812C2F36
'U3DiffPrivate.RowCore.schedule' depends on axioms: [propext, Classical.choice, Quot.sound]
LECC_U3_DIFF_CORES.lean 152B5C4C52A7D138E6BEF93731E5515FAE9059146A27E5B9B3D79C0163AF18FF
'U3DiffPrivate.RowCore.Fixed.common' depends on axioms: [propext, Classical.choice, Quot.sound]
'U3DiffPrivate.RowCore.enough_room' depends on axioms: [propext, Classical.choice, Quot.sound]
'U3DiffPrivate.RowCore.two_room' depends on axioms: [propext, Classical.choice, Quot.sound]
LECC_U3_DIFF_REPRESENT.lean 9457C6DB5DAF6BC7B15732869511ED0558DA8382C87FD0CF28019C439F54A8E4
'U3DiffPrivate.RowCore.names_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'U3DiffPrivate.RowCore.Provisional.count' depends on axioms: [propext, Classical.choice, Quot.sound]
'U3DiffPrivate.RowCore.Provisional.actual' depends on axioms: [propext, Classical.choice, Quot.sound]
LECC_U3_DIFF_REALIZE.lean A14366EB04ECADA0C65E6AFCB4C4887F419E6A169C8E5E6405EF393D53EFABC2
'U3DiffPrivate.RowCore.solve_above' depends on axioms: [propext, Classical.choice, Quot.sound]
'U3DiffPrivate.RowCore.low_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'U3DiffPrivate.RowCore.middle' depends on axioms: [propext, Classical.choice, Quot.sound]
LECC_U3_DIFF_LARGE.lean A1C4E1A460A1471BFB79543970B9F38B81181373BB3BE51E384D74C80FFC38A2
'U3DiffPrivate.RowCore.pair_cols' depends on axioms: [propext, Classical.choice, Quot.sound]
'U3DiffPrivate.RowCore.reindex' depends on axioms: [propext, Classical.choice, Quot.sound]
'U3DiffPrivate.RowCore.large' depends on axioms: [propext, Classical.choice, Quot.sound]
LECC_U3_DIFF_SMALL.lean 9CEDCAD2C78FA5A9AA759D8A1AE68A58B5F8E4C69843F1E516DECE1EB2027099
'U3DiffPrivate.RowCore.variation' depends on axioms: [propext, Classical.choice, Quot.sound]
'U3DiffPrivate.RowCore.prefer' depends on axioms: [propext, Classical.choice, Quot.sound]
'U3DiffPrivate.RowCore.small' depends on axioms: [propext, Classical.choice, Quot.sound]
LECC_U3_DIFF_MARKS.lean BDCC695DA8A678535A5FE4FE28330E4E2CB8D175F650CAD5163B2AA97226ED77
'U3DiffPrivate.RowCore.select_marks' depends on axioms: [propext, Classical.choice, Quot.sound]
'U3DiffPrivate.RowCore.Marks.nofault' depends on axioms: [propext, Classical.choice, Quot.sound]
LECC_U3_DIFF_BONUS.lean A8752468416FDA351961A7F7396265C4F10B89E0717C13A064B8F71417AF2F3A
'U3DiffPrivate.RowCore.Marks.bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'U3DiffPrivate.RowCore.Marks.bonus' depends on axioms: [propext, Classical.choice, Quot.sound]
'U3DiffPrivate.RowCore.Marks.solve' depends on axioms: [propext, Classical.choice, Quot.sound]
LECC_U3_DIFF_PAD.lean 6A0952C179D2BD84314B5DFE381F94C2F5C078D8CE530332245FD0FA8C0D7E47
'U3DiffPrivate.RowCore.padding' depends on axioms: [propext, Classical.choice, Quot.sound]
LECC_U3_DIFF_PARTIAL.lean F6EF7AC41FE270E3F4BE507AFEA8D62C2C5E60CBFED58A8D9BA621674494CF2A
'U3DiffPrivate.RowCore.Pad.mark' depends on axioms: [propext, Classical.choice, Quot.sound]
'U3DiffPrivate.RowCore.Pad.same' depends on axioms: [propext, Classical.choice, Quot.sound]
'U3DiffPrivate.RowCore.localRule' depends on axioms: [propext, Classical.choice, Quot.sound]
LECC_U3_DIFF_ROWCORE.lean 6F6E9C35F5E31A90E069189F8D2F291EDE6897A7638D24F5A2C3744C5162B7DB
'U3DiffPrivate.RowCore.All.pack' depends on axioms: [propext, Classical.choice, Quot.sound]
'U3DiffPrivate.RowCore.All.uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
'U3DiffPrivate.RowCore.All.embedded' depends on axioms: [propext, Classical.choice, Quot.sound]
'U3DiffPrivate.RowCore.hard_component' depends on axioms: [propext, Classical.choice, Quot.sound]
```
