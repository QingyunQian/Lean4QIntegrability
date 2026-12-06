"""Skip a regression case while the entries it was written against are not registered.

The regression cases of the Lean review tools read the documents, the Lean modules,
the review targets and the receipts of registered models and criteria. Such a case
names the entries it needs. It runs when all of them have a review target and is
reported as skipped otherwise, so the tools can be checked before any entry exists
and each case returns with the entries it reads.
"""

import unittest

from lean_review import registry


def needs(*names):
    """Decorate a test or a test class that reads the named review targets."""
    missing = [name for name in names if name not in registry.FOLDERS]
    return unittest.skipIf(
        missing, "written against entries that are not registered: " + ", ".join(missing)
    )
