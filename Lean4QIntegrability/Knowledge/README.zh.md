# 向 Knowledge 收录声明

[English](README.md) | 中文

本目录存放多个模型、判据或证明共用的引理和证明工具。只有维护者决定收录时，这里才增加声明。一个证明或一个模型自己用到的引理留在它旁边，不放进本目录。[检查脚本](../../tasks/check_knowledge.py)

CI 的 `knowledge` 任务在每次 PR 和推送时检查两个文件。

| 文件 | 内容 | 何时不通过 |
| --- | --- | --- |
| [声明快照](interface.json) | 本目录每个声明的种类和摘要，格式与 [Core 的接口快照](../../tasks/core/README.md#接口快照)相同 | 快照与源码不一致 |
| [签批记录](approvals.json) | 一组签名记录，每条写明批准的声明、审核者和理由 | 有公开声明不在任何一条记录中，或记录的签名无效 |

私有声明只能在所在文件内使用，不需要签批。删除声明、只改证明或注释也不需要。

每个公开定理都须通过传递公理检查，只改证明时也要检查。签批针对公开声明。[数学知识目录](../../catalog/knowledge/README.zh.md)另行收录已验收的结论。[模型和判据的收录评估](../../docs/pull_requests.zh.md#需要签名的检查)针对自然语言表述。

## 提议收录

贡献者可以先在 Issue 或证明 PR 中推荐引理。维护者决定收录后，在[单独的公共库 PR](../../docs/pull_requests.zh.md#一个-pr-只走一条通道) 中完成以下步骤。

1. 在 PR 中说明要收录哪些声明，以及哪些模型、判据或证明会共用它们。
2. 在仓库根目录重新生成快照，和源码一起提交。快照的 diff 就是这次新增的声明清单。

```sh
python3 tasks/check_knowledge.py
```

此时 `knowledge` 任务列出等待签批的声明。只差签批时，任务在 PR 上显示通过，提交状态 `merge-gate` 保持等待，维护者签批前 PR 不能合并。在默认分支上任务失败。快照与源码不一致时任务在哪里都失败。贡献者和 Agent 不运行下一节的签批命令。

## 维护者签批

维护者读过新增的声明后，用自己的人工密钥签名。命令只签还没有记录的声明，并把新记录追加到签批记录末尾，已有记录保持不变。

```sh
eval "$(python3 tasks/trusted_keys.py)"
python3 tasks/check_knowledge.py --approve --reviewer "$reviewer" --reason "$reason" --key "$human_signing_key"
python3 tasks/check_knowledge.py --check
```

把更新后的签批记录提交到同一个 PR。CI 只使用配置的可信公钥验证签名。
