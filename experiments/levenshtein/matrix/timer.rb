require_relative 'levenshtein'
4.times do
  start = Process.clock_gettime(Process::CLOCK_MONOTONIC)
  out = levenshtein(ARGV)
  elapsed = Process.clock_gettime(Process::CLOCK_MONOTONIC)-start
  puts "#{elapsed*1000} #{out.sum}"
end
