"""Skip a regression case while the entries it was written against are not registered.

Most regression cases of the Lean review tools write the documents, the review
targets and the receipts they read into a temporary directory, so they run whichever
entries the repository registers. A case that tests what an entry keeps in its own
review target, such as the tables of one chain, names the entries it needs. It runs
when all of them have a review target and is reported as skipped otherwise, so each
such case returns with the entries it reads.
"""

import unittest

from lean_review import registry


def needs(*names):
    """Decorate a test or a test class that reads the named review targets."""
    missing = [name for name in names if name not in registry.FOLDERS]
    return unittest.skipIf(
        missing, "written against entries that are not registered: " + ", ".join(missing)
    )
