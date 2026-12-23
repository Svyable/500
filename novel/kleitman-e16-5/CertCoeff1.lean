import CertDefs

namespace KleitmanE165Cert

set_option maxRecDepth 1000000 in
theorem coeff_range_1 : coeffCheckRange 10000 4096 4096 = true := by
  decide +kernel

end KleitmanE165Cert
