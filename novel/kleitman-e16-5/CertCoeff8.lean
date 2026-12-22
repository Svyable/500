import CertDefs

namespace KleitmanE165Cert

set_option maxRecDepth 1000000 in
theorem coeff_range_8 : coeffCheckRange 10000 32768 4096 = true := by
  decide +kernel

end KleitmanE165Cert
