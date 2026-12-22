import CertDefs

namespace KleitmanE165Cert

set_option maxRecDepth 1000000 in
theorem valid_ok : validCheck = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem rhs_ok : rhsCheck 10000 = true := by decide +kernel

end KleitmanE165Cert
