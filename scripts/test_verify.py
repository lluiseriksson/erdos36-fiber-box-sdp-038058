import json
from pathlib import Path
import verify_zero_float as vzf

def test_ast_audit():
    res = vzf.ast_audit_zero_float(Path(vzf.__file__).resolve())
    assert res["passed"] is True

def test_regime0_exact():
    res = vzf.verify_regime0()
    assert res["passed"] is True

def test_regime1_exact():
    res = vzf.verify_regime1()
    assert res["passed"] is True

def test_regime2_and_identities():
    assert vzf.verify_regime2_moser()["passed"] is True
    assert vzf.verify_structural_identities()["passed"] is True
