# 判据一览

[English](INDEX.md) | 中文

每次合并后，CI 运行 `python3 tasks/status.py --write`，根据本目录的判据文档生成本页，请勿手工修改。它只供浏览，各条目摘自所链接的判据文档，数学内容以原文档为准。添加判据见[提交判据的自然语言表述](README.zh.md)，进度见[当前状态](../../STATUS.zh.md)。

判据按标签分组。标签记录文献惯例把满足判据的模型称为可积还是不可积。标注「待写成严谨表述」的判据，其判别条件和设定尚未定稿。

## 标为可积

### [Reshetikhin 条件](reshetikhin_condition.zh.md)

`ReshetikhinCondition` · Lean 声明：`periodic` [`ReshetikhinCondition.criterion`](../../Lean4QIntegrability/Criteria/ReshetikhinCondition/Basic.lean)

若均匀周期最近邻链存在一种键密度，使它在三个格点上的双重交换子等于同一两格点算符的两个平移之差，则该链满足此判据。

$$
\mathcal D(H)=
\left\{ h\in\operatorname{End}(V^{\otimes2})\ \middle|\
h^\dagger=h\ \land\
\bigl(\forall N\in S\cap\{2,3,\ldots\},\ Q_N[h]=H_N\bigr)
\right\}.
$$

| 输入 | 单点自由度 | 边界 | 物理约束 | 相互作用范围 |
| --- | --- | --- | --- | --- |
| `chainFamily` | 任意 | `periodic` | 无 | 至多 2 个连续格点 |

## 标为不可积

暂无。
