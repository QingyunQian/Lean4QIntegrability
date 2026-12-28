<!--
标题用一个英文前缀、一个空格和中文或英文摘要。按主要贡献选择，配套改动写入正文。
Choose one prefix for the main contribution, then a space and an English or Chinese summary.
[Model Spec]  [Criterion Spec]  [Model Lean]  [Criterion Lean]
[Expectation]  [Specialization]  [Relation]  [Proof]
[Library]  [Infra]  [Docs]  [Maintenance]
例如 / Examples
[Proof] LocalConservedQuantityHierarchy holds on XXZ (openFree, zeroField)
[Infra] 在 CI 中报告验收记录的重放耗时

保留下面三个标题并分别填写。每个 PR 只走一条审核通道。见 CONTRIBUTING.zh.md 的「标题」。
Keep and fill in all three sections. Stick to one review lane. See “Titles” in CONTRIBUTING.md.
-->

## 贡献内容 / Contribution

<!-- 写明提交的是自然语言表述、Lean 表述、预期结果、证明、审核修正还是工具改动。链接已有 Issue、模型文档或判据文档、任务或文献，并注明实际分工。状态页和一览页不要提交，合并后由 CI 重新生成，可用 python3 tasks/status.py --diff 预览变化。预期结果和已启用的双语文档在同一个 PR 中提供中英文两版，CI 只检查配对，不做翻译。贡献需要签名回执或签批时，写明哪些检查在等维护者签名，见贡献指南的「需要签名的检查」。 -->

## 请审核者核对 / For reviewers

<!-- 自然语言表述列出关键假设和出处。新增或修订完整表述时，维护者附上收录评估报告，由审核人决定是否收录，见 tasks/admission_review/README.md。Lean 表述列出它与自然语言表述的对应。证明给出目标名、入口定理和证明思路。修复说明原问题和影响范围。修改已启用的双语文档时，注明核对过的章节，检查公式、量词和术语，并运行 python3 tasks/check_i18n.py。改动 `Lean4QIntegrability/Core/` 或根模块的 Core 导入时，说明需求、具体使用者、配套 PR 和兼容性影响。架构审核由维护者发起，作者无需回答六个问题或签名。运行 python3 tasks/check_core.py 更新接口快照，逐条说明快照中新增、删除和摘要变化的声明；定义的含义有变化时，用 python3 tasks/check_core.py --report origin/main 列出受影响的模型、判据和命题，并重新签发它们的 Lean 复核和验收记录。保留与本次贡献相关的内容即可。 -->

## 验证依据 / Verification

<!-- 自然语言表述可以给出核对的公式或定理。代码改动请列实际运行的命令及结果，完整证明请链接验收记录。 -->
