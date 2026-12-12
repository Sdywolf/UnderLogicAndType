"""Integration tests for a built Rocq checkout, run from the project root."""
import unittest

from tools.evaluate_security import measure


class EvaluationTests(unittest.TestCase):
    def test_identical_rows_have_no_counterexample(self):
        # invalid_swap installs an identical-row probe in a nested module.
        # The earlier total_private assertion still uses the genuine swap.
        row = measure(("UnknownCase", "ReviewerNotifications", "invalid_swap", "total_private"))
        self.assertEqual(row["completed"]["status"], "Unknown")
        self.assertEqual(row["completed"]["diagnostic"], "NoApplicableCompletedRule")
        self.assertIsNone(row["assumptions"])
        self.assertEqual(row["total"]["status"], "Refuted")

    def test_total_unknown_preserves_completed_audit(self):
        row = measure(("N5", "ReviewerNotifications", "public_sort_checked", "total_public"))
        self.assertEqual(row["completed"]["status"], "Verified")
        self.assertIsInstance(row["assumptions"], list)
        self.assertEqual(row["total"]["diagnostic"], "TotalDerivationUnavailable")
